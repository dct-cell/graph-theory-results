module

public import Mathlib.Data.Fintype.EquivFin
public import SixCycle.Blocks
public import SixCycle.Graph
public import SixCycle.Labels
public import SixCycle.Rules
import Mathlib.Tactic.NormNum
import SixCycle.Distances

/-!
# Verification of the rules

Let `G : GraphData Ω α d R D E r k kJ` be the data of the construction, and let `V` be a set of
words on which the distances are fixed (`Geo.FixedDistance`). We show that the graph `G.induced V`
with the labels `G.labels V` satisfies the three rules (`GraphData.rules`). So its complement has no
induced cycle of length at least six (`GraphData.no_long_cycle`), and its cliques have at most
`2 ^ R` vertices (`GraphData.cliqueNum_le`).

We write `G.Edge P L x y` if `xy` is an edge with label `(P, L)`. Then `P` is the set of rows on
which `x` and `y` agree, `L` is the set of blocks of level `t(P)` on which they agree, and we put
`T = cover L`. The rules follow from three groups of facts:

* `GraphData.agreementFacts`: if the ends of the edge `xy` differ on two blocks whose levels are at
  most `t(P)`, then by the fixed distances no word of `V` agrees with `x` on the first and with `y`
  on the second block. Moreover, `P` can be read off in every block of a level less than `t(P)` that
  is not contained in `T`.
* `GraphData.colourFacts`: the graph `J` has no triangles and no four-cycles.
* `GraphData.directionFacts`: rule (B), and two facts about four-cycles in which opposite edges have
  the same set of rows. They follow from the choice of the allowed pairs, which excludes certain
  four-cycles in which opposite edges have the same direction (`GraphData.Edge.no_parallel_pairs`).
-/

@[expose] public section

open SimpleGraph Finset

namespace SixCycle

open Geo

/-! ### Blocks of different levels -/

namespace Partitions

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R : ℕ} {T : Partitions Ω d R}

/-- If `i ≤ j ≤ R`, then every position of a block `v` of level `i` lies in a block of level `j`
that is contained in `v`. -/
theorem exists_block_subset (T : Partitions Ω d R) {i j : ℕ} {v : Finset Ω} {a : Ω}
    (hv : v ∈ T.blocks i) (ha : a ∈ v) (hij : i ≤ j) (hj : j ≤ R) :
    ∃ u ∈ T.blocks j, u ⊆ v ∧ a ∈ u := by
  induction hij with
  | refl => exact ⟨v, hv, Subset.rfl, ha⟩
  | @step j _ ih =>
    obtain ⟨u, hu, huv, hau⟩ := ih (by omega)
    rw [← (T.refines j hj).part u hu] at hau
    obtain ⟨c, hc, hac⟩ := mem_biUnion.mp hau
    obtain ⟨hc, hcu⟩ := mem_filter.mp hc
    exact ⟨c, hc, hcu.trans huv, hac⟩

/-- A larger set of rows has a larger level. -/
theorem IsRowSet.levelOf_lt {h : ℕ} {P Q : Family Ω} (hP : T.IsRowSet h P) (hQ : T.IsRowSet h Q)
    (hPQ : P ⊂ Q) : levelOf h P < levelOf h Q := by
  have hlt := card_lt_card hPQ
  rw [hP.2.2.2, hQ.2.2.2] at hlt
  exact lt_of_not_ge fun hle => hlt.not_ge (Nat.mul_le_mul_right _ hle)

end Partitions

namespace GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R D E r k kJ : ℕ}
  {G : GraphData Ω α d R D E r k kJ} {P Q S L L' U U' : Family Ω} {x y z w : Ω → α}
  {u v : Finset Ω} {i j : ℕ}

/-! ### Replacing an end of an edge -/

theorem extValues_eq (h : G.values P L x = G.values P L y) :
    G.extValues P L x = G.extValues P L y := by
  funext u
  by_cases hu : u ∈ G.outside P L
  · simp only [extValues, ite_eq_left hu]
    exact congrFun h ⟨u, hu⟩
  · simp [extValues, hu]

/-- Let `xy` be an edge with label `(P, L)`. If `z` agrees with `x` on `T` and has the same values
as `x` for `P` and for all smaller sets of rows, then `zy` is also an edge with label `(P, L)`. -/
theorem Edge.replace_left (e : G.Edge P L x y)
    (ha : ∀ i ∈ cover L, x i = z i)
    (hl : G.SameLower P x z) (hv : G.values P L x = G.values P L z)
    (hm : G.vertex P x = G.vertex P z) : G.Edge P L z y := by
  obtain ⟨w, hw, ha', hd⟩ := e.direction
  refine ⟨e.admissible, fun i hi => (ha i hi).symm.trans (e.agrees i hi),
    fun Q hQ i hi => (hl Q hQ i hi).symm.trans (e.lower Q hQ i hi), hm ▸ e.joined, w, hw,
    hv ▸ ha', ?_⟩
  rw [← G.record_eq ha, ← extValues_eq hv]
  exact hd

/-- Rule (B): if `xy` has the label `(P, L)` and `xz` has a larger label, then `zy` is an edge with
label `(P, L)`. -/
theorem Edge.nested (e : G.Edge P L x y) (e' : G.Edge Q U x z) (hPQ : P ⊂ Q)
    (hLU : cover L ⊆ cover U) : G.Edge P L z y := by
  refine e.replace_left (fun i hi => e'.agrees i (hLU hi))
    (fun S hS i hi => e'.lower S (hS.trans hPQ) i hi) ?_
    (e'.lower P hPQ univ (mem_insert_self _ _))
  funext i
  exact e'.lower P hPQ i.val (mem_insert_of_mem (mem_sdiff.mp i.property).1)

/-! ### Agreement of the two ends of an edge -/

theorem Edge.level_le (e : G.Edge P L x y) : levelOf G.h P ≤ R := e.admissible.isRowSet.2.2.1

/-- The two ends of an edge have different values at every block outside the label. -/
theorem Edge.value_ne (e : G.Edge P L x y) (hu : u ∈ G.outside P L) : G.f P u x ≠ G.f P u y := by
  obtain ⟨_, hw, h, _⟩ := e.direction
  exact h.ne hw ⟨u, hu⟩

/-- A block whose level is at most `t(P)` is contained in `T`, or it contains a block of level
`t(P)` outside the label. -/
theorem Edge.exists_outside (e : G.Edge P L x y) (hv : v ∈ G.parts.blocks i)
    (hi : i ≤ levelOf G.h P) (hvL : ¬ v ⊆ cover L) : ∃ u ∈ G.outside P L, u ⊆ v := by
  obtain ⟨a, hav, haL⟩ := not_subset.mp hvL
  obtain ⟨u, hu, huv, hau⟩ := G.parts.exists_block_subset hv hav hi e.level_le
  exact ⟨u, mem_sdiff.mpr ⟨hu, fun h => haL (subset_cover_of_mem h hau)⟩, huv⟩

/-- The ends of an edge agree on a block whose level is at most `t(P)` if and only if the block is
contained in `T`. -/
theorem Edge.subset_cover_iff (e : G.Edge P L x y) (hv : v ∈ G.parts.blocks i)
    (hi : i ≤ levelOf G.h P) : v ⊆ cover L ↔ ∀ a ∈ v, x a = y a := by
  refine ⟨fun h a ha => e.agrees a (h ha), fun h => ?_⟩
  by_contra hvL
  obtain ⟨u, hu, huv⟩ := e.exists_outside hv hi hvL
  exact e.value_ne hu (G.isLocal _ _ _ _ fun a ha => h a (huv ha))

/-- The set `P` consists of the rows on which the ends agree. -/
theorem Edge.mem_rows_iff (e : G.Edge P L x y) :
    v ∈ P ↔ v ∈ G.parts.blocks 0 ∧ ∀ a ∈ v, x a = y a := by
  conv_lhs => rw [← e.admissible.rows, inside, mem_filter]
  exact and_congr_right fun hv => e.subset_cover_iff hv (Nat.zero_le _)

/-- The set `L` consists of the blocks of level `t(P)` on which the ends agree. -/
theorem Edge.mem_blocks_iff (e : G.Edge P L x y) :
    u ∈ L ↔ u ∈ G.parts.blocks (levelOf G.h P) ∧ ∀ a ∈ u, x a = y a := by
  refine ⟨fun h => ⟨e.admissible.sub h, fun a ha => e.agrees a (subset_cover_of_mem h ha)⟩, ?_⟩
  rintro ⟨hu, h⟩
  by_contra hn
  exact e.value_ne (mem_sdiff.mpr ⟨hu, hn⟩) (G.isLocal _ _ _ _ h)

theorem Edge.row_subset_cover (e : G.Edge P L x y) (hv : v ∈ P) : v ⊆ cover L := by
  rw [← e.admissible.rows] at hv
  exact (mem_filter.mp hv).2

theorem Edge.exists_outside_row (e : G.Edge P L x y) (hv : v ∈ G.parts.blocks 0) (hvP : v ∉ P) :
    ∃ u ∈ G.outside P L, u ⊆ v :=
  e.exists_outside hv (Nat.zero_le _) fun h =>
    hvP (e.mem_rows_iff.2 ⟨hv, (e.subset_cover_iff hv (Nat.zero_le _)).1 h⟩)

/-! ### A third word -/

/-- Let `xy` be an edge between two words of `V`, and let `u` and `v` be blocks whose levels are at
most `t(P)`. If `x` and `y` differ on `u` and on `v`, then no word of `V` agrees with `x` on `u` and
with `y` on `v`. -/
theorem Edge.no_mixing (e : G.Edge P L x y) {V : Finset (Ω → α)}
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hu : u ∈ G.parts.blocks i) (hi : i ≤ levelOf G.h P) (hxyu : ¬ ∀ a ∈ u, x a = y a)
    (hv : v ∈ G.parts.blocks j) (hj : j ≤ levelOf G.h P) (hxyv : ¬ ∀ a ∈ v, x a = y a)
    (hzu : ∀ a ∈ u, z a = x a) (hzv : ∀ a ∈ v, z a = y a) : False := by
  obtain ⟨u', hu', huu⟩ := e.exists_outside hu hi (mt (e.subset_cover_iff hu hi).1 hxyu)
  obtain ⟨v', hv', hvv⟩ := e.exists_outside hv hj (mt (e.subset_cover_iff hv hj).1 hxyv)
  obtain ⟨_, hw, h, _⟩ := e.direction
  have hP := e.admissible.isRowSet
  classical
  refine hd.no_mixing G.isLocal (mem_filter.mpr ⟨mem_powerset.mpr hP.1, hP⟩)
    (fun _ h => mem_insert_of_mem (mem_sdiff.mp h).1) (G.coeff_injective hP) hx hy hz hw h hu' hv'
    ?_ (fun a ha => hzu a (huu ha)) (fun a ha => hzv a (hvv ha))
  rintro rfl
  exact e.value_ne hu' (G.isLocal _ _ _ _ fun a ha => (hzu a (huu ha)).symm.trans (hzv a (hvv ha)))

/-- Two edges with a common end. Let `xy` and `xz` be edges between words of `V`, and let `v` be a
block whose level is at most the levels of both labels. If `y` and `z` agree on `v`, but `x` and `y`
do not, then the two edges have the same label. -/
theorem Edge.label_eq (e : G.Edge P L x y) (e' : G.Edge Q U x z) {V : Finset (Ω → α)}
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hv : v ∈ G.parts.blocks i)
    (hP : i ≤ levelOf G.h P) (hQ : i ≤ levelOf G.h Q)
    (hyz : ∀ a ∈ v, y a = z a) (hxy : ¬ ∀ a ∈ v, x a = y a) : P = Q ∧ L = U := by
  have hxz : ¬ ∀ a ∈ v, x a = z a := fun h => hxy fun a ha => (h a ha).trans (hyz a ha).symm
  -- on blocks of these levels, `x` and `y` agree if and only if `x` and `z` agree
  have h₁ {j : ℕ} {u : Finset Ω} (hu : u ∈ G.parts.blocks j) (hj : j ≤ levelOf G.h Q)
      (h : ∀ a ∈ u, x a = y a) : ∀ a ∈ u, x a = z a := by
    by_contra hn
    exact e'.no_mixing hd hx hz hy hu hj hn hv hQ hxz (fun a ha => (h a ha).symm) hyz
  have h₂ {j : ℕ} {u : Finset Ω} (hu : u ∈ G.parts.blocks j) (hj : j ≤ levelOf G.h P)
      (h : ∀ a ∈ u, x a = z a) : ∀ a ∈ u, x a = y a := by
    by_contra hn
    exact e.no_mixing hd hx hy hz hu hj hn hv hP hxy (fun a ha => (h a ha).symm)
      (fun a ha => (hyz a ha).symm)
  have hPQ : P = Q := by
    ext ρ
    rw [e.mem_rows_iff, e'.mem_rows_iff]
    exact and_congr_right fun hρ => ⟨h₁ hρ (Nat.zero_le _), h₂ hρ (Nat.zero_le _)⟩
  subst hPQ
  refine ⟨rfl, ?_⟩
  ext u
  rw [e.mem_blocks_iff, e'.mem_blocks_iff]
  exact and_congr_right fun hu => ⟨h₁ hu le_rfl, h₂ hu le_rfl⟩

/-! ### Reading off the set of rows -/

/-- Let `xy` and `zw` be edges whose labels have levels greater than `i`, and let `v` be a block of
level `i` on which `x` and `y` differ and `z` and `w` differ. If inside `v` both pairs agree on the
same blocks of level `i + 1`, then the two labels have the same set of rows. -/
theorem Edge.rows_eq_of_block (e : G.Edge P L x y) (e' : G.Edge Q U z w)
    (hv : v ∈ G.parts.blocks i) (hP : i < levelOf G.h P) (hQ : i < levelOf G.h Q)
    (hxy : ¬ ∀ a ∈ v, x a = y a) (hzw : ¬ ∀ a ∈ v, z a = w a)
    (h : ∀ c ∈ G.parts.blocks (i + 1), c ⊆ v →
      ((∀ a ∈ c, x a = y a) ↔ ∀ a ∈ c, z a = w a)) : P = Q := by
  rw [← e.subset_cover_iff hv hP.le] at hxy
  rw [← e'.subset_cover_iff hv hQ.le] at hzw
  refine (e.admissible.reads i hP v hv hxy).symm.trans
    (Eq.trans ?_ (e'.admissible.reads i hQ v hv hzw))
  apply congrArg (G.dec i v)
  ext c
  simp only [inside, mem_filter]
  refine and_congr_right fun ⟨hc, hcv⟩ => ?_
  rw [e.subset_cover_iff hc hP, e'.subset_cover_iff hc hQ]
  exact h c hc hcv

/-- Opposite edges of a four-cycle. Let `xy` and `zw` be edges between words of `V`, and let `ρ` and
`σ` be rows on each of which `x` and `y` differ and `z` and `w` differ. If `y` and `z` agree on `ρ`
and `w` and `x` agree on `σ`, then the two labels have the same set of rows. -/
theorem Edge.rows_eq_of_opposite (e : G.Edge P L x y) (e' : G.Edge Q U z w) {V : Finset (Ω → α)}
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V) {ρ σ : Finset Ω}
    (hρ : ρ ∈ G.parts.blocks 0) (hxyρ : ¬ ∀ a ∈ ρ, x a = y a) (hzwρ : ¬ ∀ a ∈ ρ, z a = w a)
    (hσ : σ ∈ G.parts.blocks 0) (hxyσ : ¬ ∀ a ∈ σ, x a = y a) (hzwσ : ¬ ∀ a ∈ σ, z a = w a)
    (hyz : ∀ a ∈ ρ, y a = z a) (hwx : ∀ a ∈ σ, w a = x a) : P = Q := by
  have hP := e.admissible.isRowSet.2.1
  have hQ := e'.admissible.isRowSet.2.1
  refine e.rows_eq_of_block e' hρ hP hQ hxyρ hzwρ fun c hc hcρ => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    exact e'.no_mixing hd hz hw hx hc hQ hn hσ (Nat.zero_le _) hzwσ
      (fun a ha => (h a ha).trans (hyz a (hcρ ha))) (fun a ha => (hwx a ha).symm)
  · by_contra hn
    exact e.no_mixing hd hx hy hw hσ (Nat.zero_le _) hxyσ hc hP hn hwx
      (fun a ha => ((hyz a (hcρ ha)).trans (h a ha)).symm)

/-! ### Two pairs of parallel edges -/

/-- Let `xy` and `wz` be edges whose labels have the same set of rows `P`. If `x = w` and `y = z` on
some block outside `L`, then the two edges have the same direction, and both pairs are allowed for
this direction. -/
theorem Edge.common_direction (e : G.Edge P L x y) (e' : G.Edge P L' w z)
    (hv : v ∈ G.outside P L) (hx : ∀ a ∈ v, x a = w a) (hy : ∀ a ∈ v, y a = z a) :
    ∃ q, G.allowed.ok P q (G.record L x) (G.extValues P L x) (G.extValues P L y) ∧
      G.allowed.ok P q (G.record L' w) (G.extValues P L' w) (G.extValues P L' z) := by
  have hx' := G.isLocal P v x w hx
  have hy' := G.isLocal P v y z hy
  have hv' : v ∈ G.outside P L' := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => e.value_ne hv ?_⟩
    rw [hx', hy']
    exact G.isLocal _ _ _ _ fun a ha => e'.agrees _ (subset_cover_of_mem h ha)
  obtain ⟨q, _, h, hq⟩ := e.direction
  obtain ⟨q', _, h', hq'⟩ := e'.direction
  have h₁ : scaled (G.index P v) (G.f P v y) - scaled (G.index P v) (G.f P v x) = q :=
    h.scaled_sub ⟨v, hv⟩
  have h₂ : scaled (G.index P v) (G.f P v z) - scaled (G.index P v) (G.f P v w) = q' :=
    h'.scaled_sub ⟨v, hv'⟩
  rw [hx', hy'] at h₁
  exact ⟨q, hq, h₂.symm.trans h₁ ▸ hq'⟩

/-- Let `v` be a block outside `L` that is contained in `cover U` and in `cover U'`. Then the values
of `x` and `y` at `v`, which are different, occur in the record of `x` for `U` and in the record of
`y` for `U'` at the same place. -/
theorem Edge.meet (e : G.Edge P L x y) (hv : v ∈ G.outside P L) (hU : v ⊆ cover U)
    (hU' : v ⊆ cover U') :
    Meet (G.record U x) (G.record U' y) (G.extValues P L x) (G.extValues P L y) := by
  refine ⟨(P, v), v, ?_, ?_, ?_⟩
  · simp [record, extValues, hU, hv]
  · simp [record, extValues, hU', hv]
  · simpa only [extValues, ite_eq_left hv] using e.value_ne hv

/-- Let `xy`, `wz` be edges with the set of rows `P`, and let `xw`, `yz` be edges with the set of
rows `Q`. It is impossible that a block outside the label of `xy` is contained in the labels of
`xw` and `yz`, while a block outside the label of `xw` is contained in the labels of `xy` and `wz`.
Otherwise `xy` and `wz` have the same direction, and so do `xw` and `yz`, and this is excluded by
the choice of the allowed pairs. -/
theorem Edge.no_parallel_pairs (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge Q U' y z)
    (hu : u ∈ G.outside P L) (huU : u ⊆ cover U) (huU' : u ⊆ cover U')
    (hv : v ∈ G.outside Q U) (hvL : v ⊆ cover L) (hvL' : v ⊆ cover L') : False := by
  obtain ⟨_, hxy, hwz⟩ := xy.common_direction wz hu
    (fun _ h => xw.agrees _ (huU h)) (fun _ h => yz.agrees _ (huU' h))
  obtain ⟨_, hxw, hyz⟩ := xw.common_direction yz hv
    (fun _ h => xy.agrees _ (hvL h)) (fun _ h => wz.agrees _ (hvL' h))
  exact G.allowed.cross hxy hwz hxw hyz (xw.meet hv hvL hvL') (xy.meet hu huU huU')

/-- Let `P` be the set of rows of the opposite edges `xy` and `wz` of a four-cycle, and let `Q` be
that of `xw` and `yz`. Then `P ⊆ Q` or `Q ⊆ P`. -/
theorem Edge.rows_comparable (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge Q U' y z) : P ⊆ Q ∨ Q ⊆ P := by
  by_contra! h
  obtain ⟨σ, hσ, hσQ⟩ := not_subset.mp h.1
  obtain ⟨ρ, hρ, hρP⟩ := not_subset.mp h.2
  obtain ⟨u, hu, huρ⟩ := xy.exists_outside_row (xw.mem_rows_iff.1 hρ).1 hρP
  obtain ⟨v, hv, hvσ⟩ := xw.exists_outside_row (xy.mem_rows_iff.1 hσ).1 hσQ
  exact xy.no_parallel_pairs wz xw yz
    hu (huρ.trans (xw.row_subset_cover hρ)) (huρ.trans (yz.row_subset_cover hρ))
    hv (hvσ.trans (xy.row_subset_cover hσ)) (hvσ.trans (wz.row_subset_cover hσ))

/-- Let the opposite edges `xy` and `wz` of a four-cycle have the same label, and suppose that the
sets of rows of `xw` and `yz` strictly contain theirs. Then the set of positions of `xw` contains
that of `xy`. Otherwise `x` and `w` differ on a block of `L`. Inside this block the ends of `xw` and
the ends of `yz` agree on the same smaller blocks, so these two edges have the same set of rows,
which contradicts `Edge.no_parallel_pairs`. -/
theorem Edge.cover_subset (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge S U' y z) (hL : cover L = cover L') (hPQ : P ⊂ Q)
    (hPS : P ⊂ S) : cover L ⊆ cover U := by
  by_contra hn
  obtain ⟨a, haL, haU⟩ := not_subset.mp hn
  obtain ⟨v, hvL, hav⟩ := mem_biUnion.mp haL
  have hv := xy.admissible.sub hvL
  replace hvL : v ⊆ cover L := subset_cover_of_mem hvL
  have hvL' : v ⊆ cover L' := hvL.trans hL.subset
  have hvU : ¬ v ⊆ cover U := fun h => haU (h hav)
  have hQ := xy.admissible.isRowSet.levelOf_lt xw.admissible.isRowSet hPQ
  have hS := xy.admissible.isRowSet.levelOf_lt yz.admissible.isRowSet hPS
  have hiff {c : Finset Ω} (hc : c ⊆ v) : (∀ a ∈ c, x a = w a) ↔ ∀ a ∈ c, y a = z a := by
    refine forall₂_congr fun a ha => ?_
    rw [xy.agrees a (hvL (hc ha)), wz.agrees a (hvL' (hc ha))]
  have hxw : ¬ ∀ a ∈ v, x a = w a := mt (xw.subset_cover_iff hv hQ.le).2 hvU
  obtain rfl : Q = S := xw.rows_eq_of_block yz hv hQ hS hxw (mt (hiff Subset.rfl).2 hxw)
    fun c _ hc => hiff hc
  obtain ⟨u, hu, huv⟩ := xw.exists_outside hv hQ.le hvU
  obtain ⟨ρ, hρ, hρP⟩ := not_subset.mp hPQ.2
  obtain ⟨u', hu', huρ⟩ := xy.exists_outside_row (xw.mem_rows_iff.1 hρ).1 hρP
  exact xy.no_parallel_pairs wz xw yz
    hu' (huρ.trans (xw.row_subset_cover hρ)) (huρ.trans (yz.row_subset_cover hρ))
    hu (huv.trans hvL) (huv.trans hvL')

end GraphData

/-! ### The graph `J` -/

namespace ColouredGraph

variable {C Q : Type} {k : ℕ} (J : ColouredGraph C Q k)

/-- Let `xy` be an edge of colour `a`, and let `x`, `y`, `z`, `w` be a closed walk whose other three
steps may also stay at a vertex. Then one of these three steps is an edge of colour `a`. -/
theorem colour_repeats {x y z w : Q} {a b c d : C} (hxy : J.rel x y a)
    (hyz : y = z ∨ J.rel y z b) (hzw : z = w ∨ J.rel z w c) (hwx : w = x ∨ J.rel w x d) :
    (J.rel y z b ∧ a = b) ∨ (J.rel z w c ∧ a = c) ∨ (J.rel w x d ∧ a = d) := by
  rcases hyz with rfl | hyz <;> rcases hzw with rfl | hzw <;> rcases hwx with rfl | hwx
  · exact (J.loopless hxy).elim
  · exact .inr (.inr ⟨hwx, J.unique hxy (J.symm hwx)⟩)
  · exact .inr (.inl ⟨hzw, J.unique hxy (J.symm hzw)⟩)
  · exact (J.triangle hxy hzw hwx).elim
  · exact .inl ⟨hyz, J.unique hxy (J.symm hyz)⟩
  · exact (J.triangle hxy hyz hwx).elim
  · exact (J.triangle hxy hyz hzw).elim
  · rcases J.square hxy hyz hzw hwx with rfl | rfl
    · exact .inl ⟨hyz, J.unique hxy (J.symm hyz)⟩
    · exact .inr (.inr ⟨hwx, J.unique hxy (J.symm hwx)⟩)

end ColouredGraph

/-! ### The three groups of facts -/

namespace GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] {d R D E r k kJ : ℕ}

theorem Edge.rows_eq {G : GraphData Ω α d R D E r k kJ} {P L : Family Ω} {x y : Ω → α}
    (e : G.Edge P L x y) : G.parts.rows x y = P := by
  ext v
  rw [e.mem_rows_iff]
  exact G.parts.mem_agree

theorem Edge.labelBlocks_eq {G : GraphData Ω α d R D E r k kJ} {P L : Family Ω} {x y : Ω → α}
    (e : G.Edge P L x y) : G.parts.labelBlocks G.h x y = L := by
  ext u
  rw [e.mem_blocks_iff, Partitions.labelBlocks, e.rows_eq]
  exact G.parts.mem_agree

variable (G : GraphData Ω α d R D E r k kJ) (V : Finset (Ω → α))

/-- The labels of the pairs of words in `V`. -/
def labels : Labels Ω ↥V := G.parts.labels G.h (fun x => x.val)

variable {V} {x y z w : ↥V} {u : Finset Ω}

/-- If `x` and `y` are adjacent, then `xy` is an edge with the label given by `G.labels V`. -/
theorem edge_of_adj (h : (G.induced V).Adj x y) :
    G.Edge ((G.labels V).rows x y) ((G.labels V).blocks x y) x.val y.val := by
  obtain ⟨P, L, (e : G.Edge P L x.val y.val)⟩ := h
  change G.Edge (G.parts.rows x.val y.val) (G.parts.labelBlocks G.h x.val y.val) x.val y.val
  rw [e.rows_eq, e.labelBlocks_eq]
  exact e

theorem mem_labels_rows :
    u ∈ (G.labels V).rows x y ↔ u ∈ G.parts.blocks 0 ∧ ∀ a ∈ u, x.val a = y.val a :=
  G.parts.mem_agree

theorem labels_symm (x y : ↥V) : (G.labels V).label x y = (G.labels V).label y x := by
  have h : G.parts.labelBlocks G.h x.val y.val = G.parts.labelBlocks G.h y.val x.val := by
    unfold Partitions.labelBlocks Partitions.rows
    rw [G.parts.agree_symm 0 x.val y.val, G.parts.agree_symm _ x.val y.val]
  exact Prod.ext (G.parts.agree_symm 0 _ _) (congrArg cover h)

/-- If `xy` and `xz` have the same label, then `y` and `z` agree on its positions. -/
theorem eq_of_label_eq (h : (G.labels V).label x y = (G.labels V).label x z) {a : Ω}
    (ha : a ∈ (G.labels V).set x y) : y.val a = z.val a :=
  (G.parts.agree_on_cover ha).symm.trans
    (G.parts.agree_on_cover ((congrArg Prod.snd h).subset ha))

variable (V)

/-- The facts about agreement. Here we use that the distances are fixed on `V`. -/
theorem agreementFacts
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V) :
    AgreementFacts (G.induced V) (G.labels V) where
  symm := G.labels_symm
  trans hxy hxz := G.parts.agree_trans hxy hxz
  compare {x y z} hyz := by
    by_contra! h
    obtain ⟨u, hu, huz⟩ := not_subset.mp h.1
    obtain ⟨v, hv, hvy⟩ := not_subset.mp h.2
    obtain ⟨hu, hxy⟩ := G.mem_labels_rows.1 hu
    obtain ⟨hv, hxz⟩ := G.mem_labels_rows.1 hv
    refine (G.edge_of_adj hyz).no_mixing hd y.2 z.2 x.2 hu (Nat.zero_le _) (fun h' => huz ?_)
      hv (Nat.zero_le _) (fun h' => hvy ?_) hxy hxz
    · exact G.mem_labels_rows.2 ⟨hu, fun a ha => (hxy a ha).trans (h' a ha)⟩
    · exact G.mem_labels_rows.2 ⟨hv, fun a ha => (hxz a ha).trans (h' a ha).symm⟩
  set_subset {x y z} hxy _ hyz hl hr a ha := by
    obtain ⟨v, hv, hav⟩ := mem_biUnion.mp ha
    refine ((G.edge_of_adj hyz).subset_cover_iff ((G.edge_of_adj hxy).admissible.sub hv)
      (levelOf_mono hr.1)).2 (fun b hb => ?_) hav
    exact G.eq_of_label_eq hl (subset_cover_of_mem hv hb)
  label_eq_of_row {x y z} hxy hxz h := by
    obtain ⟨u, hu, hu'⟩ := not_subset.mp h
    obtain ⟨hu, hyz⟩ := G.mem_labels_rows.1 hu
    obtain ⟨hP, hL⟩ := (G.edge_of_adj hxy).label_eq (G.edge_of_adj hxz) hd x.2 y.2 z.2 hu
      (Nat.zero_le _) (Nat.zero_le _) hyz fun h' => hu' (G.mem_labels_rows.2 ⟨hu, h'⟩)
    exact Prod.ext hP (congrArg cover hL)
  label_eq_of_block {x y z w} hxy hxz hwy _ hl hy hz h := by
    obtain ⟨a, ha, ha'⟩ := not_subset.mp h
    obtain ⟨v, hv, hav⟩ := mem_biUnion.mp ha
    have hv₀ := (G.edge_of_adj hwy).admissible.sub hv
    have hxy' : ¬ ∀ b ∈ v, x.val b = y.val b := fun h' =>
      ha' (((G.edge_of_adj hxy).subset_cover_iff hv₀ (levelOf_mono hy)).2 h' hav)
    obtain ⟨hP, hL⟩ := (G.edge_of_adj hxy).label_eq (G.edge_of_adj hxz) hd x.2 y.2 z.2 hv₀
      (levelOf_mono hy) (levelOf_mono hz)
      (fun b hb => G.eq_of_label_eq hl (subset_cover_of_mem hv hb)) hxy'
    exact Prod.ext hP (congrArg cover hL)
  rows_eq_of_opposite {x y z w} s := by
    rintro ⟨ρ, hρ, hρ₁, hρ₂⟩ ⟨σ, hσ, hσ₁, hσ₂⟩
    obtain ⟨hρ, hyz⟩ := G.mem_labels_rows.1 hρ
    obtain ⟨hσ, hwx⟩ := G.mem_labels_rows.1 hσ
    exact (G.edge_of_adj s.xy).rows_eq_of_opposite (G.edge_of_adj s.zw) hd x.2 y.2 z.2 w.2
      hρ (fun h => hρ₁ (G.mem_labels_rows.2 ⟨hρ, h⟩)) (fun h => hρ₂ (G.mem_labels_rows.2 ⟨hρ, h⟩))
      hσ (fun h => hσ₁ (G.mem_labels_rows.2 ⟨hσ, h⟩)) (fun h => hσ₂ (G.mem_labels_rows.2 ⟨hσ, h⟩))
      hyz hwx

/-- The facts that follow from the graph `J`. If `xy` is an edge with label `(Q, L)`, then the
vertices `G.vertex P x` and `G.vertex P y` of `J` are equal for every `P ⊂ Q`, and for `P = Q` they
are joined by an edge of colour `L`. So a triangle or a four-cycle whose sets of rows all contain
`P` gives a closed walk in `J`. -/
theorem colourFacts : ColourFacts (G.induced V) (G.labels V) := by
  -- a label is determined by its set of rows and its set of blocks
  have label_eq {x y z w : ↥V} (hr : (G.labels V).rows x y = (G.labels V).rows z w)
      (hb : (G.labels V).blocks x y = (G.labels V).blocks z w) :
      (G.labels V).label x y = (G.labels V).label z w := Prod.ext hr (congrArg cover hb)
  -- the vertices of `J` given by the ends of an edge `xy` and a set of rows `P ⊆ rows x y`
  have joined {P : Family Ω} {x y : ↥V} (h : (G.induced V).Adj x y)
      (hP : P = (G.labels V).rows x y) :
      G.J.rel (G.vertex P x) (G.vertex P y) ((G.labels V).blocks x y) :=
    hP ▸ (G.edge_of_adj h).joined
  have fixed {P : Family Ω} {x y : ↥V} (h : (G.induced V).Adj x y)
      (hP : P ⊂ (G.labels V).rows x y) : G.vertex P x = G.vertex P y :=
    (G.edge_of_adj h).lower P hP univ (mem_insert_self _ _)
  have step {P : Family Ω} {x y : ↥V} (h : (G.induced V).Adj x y)
      (hP : P ⊆ (G.labels V).rows x y) : G.vertex P x = G.vertex P y ∨
        G.J.rel (G.vertex P x) (G.vertex P y) ((G.labels V).blocks x y) :=
    hP.eq_or_ssubset.symm.imp (fixed h) (joined h)
  have rows_eq {P : Family Ω} {x y : ↥V} (h : (G.induced V).Adj x y)
      (hP : P ⊆ (G.labels V).rows x y)
      (hJ : G.J.rel (G.vertex P x) (G.vertex P y) ((G.labels V).blocks x y)) :
      P = (G.labels V).rows x y :=
    hP.eq_or_ssubset.resolve_right fun h' => G.J.loopless (fixed h h' ▸ hJ)
  refine ⟨fun {x y z} hxy hxz hyz hr hs => ?_, fun {x y z w} s hyz hzw hwx => ?_,
    fun {x y z w} s hr hz hw => ?_⟩
  · have hs := hs.eq_or_ssubset.resolve_left fun h =>
      G.J.triangle (joined hxy rfl) (joined hyz h) (G.J.symm (joined hxz hr))
    refine ⟨label_eq hr (G.J.unique (joined hxy rfl) ?_), hs⟩
    rw [fixed hyz hs]
    exact joined hxz hr
  · rcases G.J.colour_repeats (joined s.xy rfl) (step s.yz hyz) (step s.zw hzw) (step s.wx hwx)
      with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
    · exact .inl (label_eq (rows_eq s.yz hyz h) hc)
    · exact .inr (.inl (label_eq (rows_eq s.zw hzw h) hc))
    · exact .inr (.inr (label_eq (rows_eq s.wx hwx h) hc))
  · have hyz := joined s.yz hr
    have hrw := hr.trans (Labels.rows_eq_of_label_eq hw)
    have hwx := joined s.wx hrw
    rcases G.J.square (joined s.xy rfl) hyz (joined s.zw (Labels.rows_eq_of_label_eq hz)) hwx
      with h | h
    · rw [← h] at hyz
      exact label_eq hr (G.J.unique (joined s.xy rfl) (G.J.symm hyz))
    · rw [← h] at hwx
      exact (label_eq hrw (G.J.unique (joined s.xy rfl) (G.J.symm hwx))).trans hw.symm

/-- Rule (B) and the facts that follow from the choice of the allowed pairs. -/
theorem directionFacts : DirectionFacts (G.induced V) (G.labels V) where
  nested hxy hxz h := ((G.edge_of_adj hxy).nested (G.edge_of_adj hxz) h.1 h.2).symm.adj
  rows_comparable s hP hQ := (G.edge_of_adj s.xy).rows_comparable
    (hP ▸ (G.edge_of_adj s.zw).symm) (hQ ▸ (G.edge_of_adj s.wx).symm) (G.edge_of_adj s.yz)
  set_subset s hl hyz hwx := (G.edge_of_adj s.xy).symm.cover_subset
    (Labels.rows_eq_of_label_eq hl ▸ G.edge_of_adj s.zw) (G.edge_of_adj s.yz)
    (G.edge_of_adj s.wx).symm (congrArg Prod.snd hl) hyz hwx

/-! ### The three rules and their consequences -/

/-- The labels satisfy the three rules. -/
theorem rules (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V) :
    Rules (G.induced V) (G.labels V) :=
  .of_facts (G.agreementFacts V hd) (G.colourFacts V) (G.directionFacts V)

/-- The cliques have at most `2 ^ R` vertices. -/
theorem cliqueNum_le
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V) :
    (G.induced V).cliqueNum ≤ 2 ^ R := by
  have h {x y : ↥V} (h : (G.induced V).Adj x y) := (G.edge_of_adj h).admissible.isRowSet
  exact (G.rules V hd).cliqueNum_le (G.agreementFacts V hd) (levelOf G.h)
    (fun e => ⟨(h e).2.1, (h e).2.2.1⟩) fun e e' => (h e).levelOf_lt (h e')

/-- The complement has no induced cycle of length at least six. -/
theorem no_long_cycle
    (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V)
    (ℓ : ℕ) (hl : 6 ≤ ℓ) : IsEmpty (cycleGraph ℓ ↪g (G.induced V)ᶜ) :=
  (G.rules V hd).no_long_cycle ℓ hl

end GraphData

end SixCycle
