module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import SixCycle.Deletion
public import SixCycle.Graph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SixCycle.Distances

/-!
# The alphabet

All parameters except the base `r` are fixed now. Let `E = 1000 * D * e` and `q = r ^ E`. The maps
have their values in the set `Geo.Grid E r` with `q` elements, the alphabet has `N = q ^ (D ^ 4)`
letters, and there are `m = N ^ B` possible restrictions of a word to a row. The structure
`Alphabet` consists of maps with the property `ShortLists` for one value of `r` and of the numerical
estimates for this `r` that are used in the construction. The main result `exists_alphabet` says
that such maps exist and that all these estimates hold for every sufficiently large `r`.

Before this we collect some facts that are needed to define the graph for given maps: a numbering of
the blocks (`Geo.index`), the extension of the partitions to all levels (`Partitions.capped`), and a
large set of words on which all distances between the values of the maps are constant
(`GraphData.exists_distance_class`).
-/

@[expose] public section

open Finset Filter

namespace SixCycle

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R D E r k kJ : ℕ}

/-! ### Blocks and distances -/

namespace Geo

/-- A numbering of the blocks. The number of a nonempty set `u` is the number of one of its elements
in a fixed numbering of `Ω`. So disjoint nonempty sets have different numbers. -/
noncomputable def index (hD : Fintype.card Ω ≤ D) (hd : 0 < D)
    (_ : Family Ω) (u : Finset Ω) : Fin D := by
  classical
  exact if h : u.Nonempty then Fin.castLE hD (Fintype.equivFin Ω h.choose)
    else ⟨0, hd⟩

/-- Different blocks of the level of `P` have different numbers. -/
theorem index_inj (hD : Fintype.card Ω ≤ D) (hd : 0 < D)
    (T : Partitions Ω d R) (h : ℕ) (P : Family Ω) (hl : T.IsRowSet h P) :
    Set.InjOn (index hD hd P) (↑(T.blocks (levelOf h P)) : Set (Finset Ω)) := by
  classical
  intro u hu v hv he
  have H := T.equal (levelOf h P) hl.2.2.1
  have hu' : u.Nonempty := card_pos.mp ((H.width u hu).symm ▸ H.pos)
  have hv' : v.Nonempty := card_pos.mp ((H.width v hv).symm ▸ H.pos)
  simp only [index, dite_eq_left hu', dite_eq_left hv'] at he
  have hc : hu'.choose = hv'.choose := (Fintype.equivFin Ω).injective
    (Fin.ext (congrArg (fun z : Fin D => z.val) he))
  by_contra hne
  exact disjoint_left.mp (H.disj u hu v hv hne) hu'.choose_spec (hc.symm ▸ hv'.choose_spec)

end Geo

namespace Partitions

/-- The same partitions, where the partition of level `R` is repeated for all levels above `R`. Then
`indices h P` is small for every `P`, also if `P` is not a set of rows of the right size. -/
def capped (T : Partitions Ω d R) : Partitions Ω d R where
  blocks j := T.blocks (min j R)
  equal j hj := by
    rw [min_eq_left hj]
    exact T.equal j hj
  refines j hj := by
    rw [min_eq_left hj.le, min_eq_left hj]
    exact T.refines j hj

/-- For every `P` there are at most `numBlocks d R + 1` sets in `indices h P`. -/
theorem card_capped_indices_le (T : Partitions Ω d R) (hd : 0 < d) (h : ℕ) (P : Family Ω) :
    (T.capped.indices h P).card ≤ numBlocks d R + 1 := by
  have hj : min (levelOf h P) R ≤ R := min_le_right _ _
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (T.equal _ hj).count.trans_le ?_
  exact Nat.pow_le_pow_right hd (Nat.pow_le_pow_right (by decide : 0 < 20) hj)

/-- There are at most `2 ^ d` sets of rows. -/
theorem card_rowSets_le (T : Partitions Ω d R) (h : ℕ) : (T.rowSets h).card ≤ 2 ^ d := by
  classical
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset, (T.equal 0 (Nat.zero_le _)).count]
  simp [numBlocks]

end Partitions

/-- Let `m ^ d` be the number of all words. There is a set `V` of at least `m ^ (d - 1)` words on
which all distances between the values of the maps are constant, if `m` is at least the number of
possible vectors of distances. -/
theorem GraphData.exists_distance_class (G : GraphData Ω α d R D E r k kJ) [Fintype α] {m : ℕ}
    (hd : 1 ≤ d) (hm : 0 < m) (hsize : Fintype.card α ^ Fintype.card Ω = m ^ d)
    (hdist : (E * r ^ 2 + 1) ^ (2 ^ d * (D + 1) ^ 2) ≤ m) :
    ∃ V : Finset (Ω → α), Geo.FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V ∧
      m ^ (d - 1) ≤ V.card := by
  classical
  obtain ⟨V, hV, hs⟩ := Geo.exists_fixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f
    (W := D + 1) fun P hP => (G.parts.card_indices_le (mem_filter.mp hP).2.2.2.1).trans
      (Nat.add_le_add_right G.card_le 1)
  refine ⟨V, hV, Nat.le_of_mul_le_mul_left ?_ hm⟩
  rw [← pow_succ', Nat.sub_add_cancel hd, ← hsize]
  refine hs.trans (Nat.mul_le_mul_right _ (le_trans ?_ hdist))
  exact Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.mul_le_mul_right _ (G.parts.card_rowSets_le G.h))

/-! ### Two estimates -/

/-- For `N = q ^ (D ^ 4)` and `l = q ^ (D ^ 2 / 8)` the logarithm of `l` to base `N` is less than
`1 / D ^ 2`. -/
theorem logb_listBound_lt {q : ℕ} (hD : 0 < D) (hq : 1 < q) :
    Real.logb ((q ^ D ^ 4 : ℕ) : ℝ) ((q ^ (D ^ 2 / 8) : ℕ) : ℝ) < 1 / (D : ℝ) ^ 2 := by
  have hq' : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hlt : ((D ^ 2 / 8 : ℕ) : ℝ) < (D : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_lt_self (Nat.pow_pos hD : 0 < D ^ 2) (by decide : 1 < 8)
  rw [Real.logb, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_pow,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ < (D : ℝ) ^ 2 * Real.log (q : ℝ) * (D : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hq') (by positivity)
    _ = 1 * ((D : ℝ) ^ 4 * Real.log (q : ℝ)) := by ring

/-- There are at most `r ^ E` possible vectors of distances. Indeed, we consider at most
`2 ^ d * (D + 1) ^ 2` distances, and each of them is an integer between `0` and `E * r ^ 2`. -/
theorem distance_vectors_le (hr : 1 < r) (hE : E < r) (hd : 3 * 2 ^ d * (D + 1) ^ 2 ≤ E) :
    (E * r ^ 2 + 1) ^ (2 ^ d * (D + 1) ^ 2) ≤ r ^ E := by
  have hr₀ : 0 < r := Nat.zero_lt_of_lt hr
  have hbase : E * r ^ 2 + 1 ≤ r ^ 3 := by
    calc
      _ ≤ E * r ^ 2 + r ^ 2 := Nat.add_le_add_left (Nat.pow_pos hr₀) _
      _ = (E + 1) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hE
      _ = r ^ 3 := by ring
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.pow_le_pow_right hr₀ hd

/-! ### The alphabet for a large base -/

namespace Params

variable {ε : ℝ} (p : Params ε)

/-- The number `l = q ^ (D ^ 2 / 8)` with `q = r ^ E`. The words that are hit by many lists have
fewer than `l` different restrictions to a given set. -/
abbrev listBound (E r : ℕ) := (r ^ E) ^ (p.D ^ 2 / 8)

/-- The number `r ^ (50 * D * e)`. It is the twentieth root of `q = r ^ E` if `E = 1000 * D * e`. -/
abbrev qRoot (e r : ℕ) := r ^ (50 * p.D * e)

/-- The number `m = N ^ B` of all words on a row, where `N` is the size of the alphabet. -/
abbrev rowSize (E r : ℕ) := Fintype.card (Fin (p.N (r ^ E))) ^ p.B

end Params

/-- The maps `f_{P,u}` for the base `r` together with the numerical estimates that hold for this
`r`. Let `q = r ^ E`. The alphabet `Fin (p.N q)` has `N = q ^ (D ^ 4)` letters, and `m = N ^ B` is
the number of words on a row. -/
structure Alphabet {ε : ℝ} (p : Params ε) (T : Partitions (Fin p.D) p.d p.R)
    (e E r : ℕ) where
  /-- The maps `f_{P,u}`. -/
  f : Maps (Fin p.D) (Fin (p.N (r ^ E))) (Geo.Grid E r)
  /-- The value `f_{P,u}(x)` only depends on the letters of `x` in `u`. -/
  isLocal : IsLocal f
  /-- The words that are hit by at least `M` lists of at most `r ^ E / r ^ e` values have fewer than
  `l = p.listBound E r` different restrictions to a given set. -/
  lists : ShortLists (p.listBound E r) p.M (r ^ E / r ^ e) p.s (T.indices p.h) f
  /-- The logarithm of `l` to base `N` is less than `1 / D ^ 2`. -/
  logb_listBound :
    Real.logb (Fintype.card (Fin (p.N (r ^ E)))) (p.listBound E r) < 1 / (p.D : ℝ) ^ 2
  /-- The number `l` is positive. -/
  listBound_pos : 0 < p.listBound E r
  /-- The loss in the choice of the hits is at most a factor `N`. -/
  hitLoss_le : hitLoss p.D ≤ Fintype.card (Fin (p.N (r ^ E)))
  /-- The base is at least `2`. -/
  one_lt_base : 1 < r
  /-- The base is large in terms of `D` and `E`. -/
  pow_le_base : (3 * p.D) ^ (E * p.D) ≤ r
  /-- The number `p.qRoot e r` is the twentieth root of `q`. -/
  qRoot_pow : p.qRoot e r ^ 20 = r ^ E
  /-- The maps have their values in a set with `q` elements. -/
  card_values : Fintype.card (Geo.Grid E r) = r ^ E
  /-- The alphabet has `N` letters. -/
  card_letters : Fintype.card (Fin (p.N (r ^ E))) = p.N (r ^ E)
  /-- The alphabet has at least two letters. -/
  one_lt_card_letters : 1 < Fintype.card (Fin (p.N (r ^ E)))
  /-- There are at least two words on a row. -/
  one_lt_rowSize : 1 < p.rowSize E r
  /-- The number `m` is a power of `r` with an exponent that does not depend on `r`. -/
  rowSize_eq : p.rowSize E r = r ^ (E * p.μ * p.B)
  /-- There are `N ^ D = m ^ d` words. -/
  card_words : Fintype.card (Fin (p.N (r ^ E))) ^ Fintype.card (Fin p.D) =
    (p.rowSize E r) ^ p.d
  /-- The number of possible vectors of distances is at most `m`. -/
  distance_vectors_le : (E * r ^ 2 + 1) ^ (2 ^ p.d * (p.D + 1) ^ 2) ≤ p.rowSize E r

/-- **The choice of the alphabet.** Let `E = 1000 * D * e` be sufficiently large in terms of `d` and
`D`, and suppose that no set `indices h P` has more than `D + 1` elements. Then for every
sufficiently large `r` there are maps with short lists for which all estimates in `Alphabet` hold.
-/
theorem exists_alphabet {ε : ℝ} (p : Params ε) (T : Partitions (Fin p.D) p.d p.R) {e E : ℕ}
    (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hcost : 3 * 2 ^ p.d * (p.D + 1) ^ 2 ≤ E)
    (hpos : ∀ P, (T.indices p.h P).card ≤ p.D + 1) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Alphabet p T e E r) := by
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop E,
    eventually_ge_atTop ((3 * p.D) ^ (E * p.D)), eventually_ge_atTop (hitLoss p.D),
    eventually_gt_atTop ((p.s + 1) * 2 ^ p.D * 2 ^ (2 * 2 ^ 2 ^ p.D))]
    with r hr hrE hu hlarge hcount
  have hE₀ : 0 < E := hE ▸ Nat.mul_pos (Nat.mul_pos (by decide) p.D_pos) he
  have hq : r ≤ r ^ E := Nat.le_self_pow hE₀.ne' _
  have hq₁ : 1 < r ^ E := hr.trans_le hq
  have hN : Fintype.card (Fin (p.N (r ^ E))) = p.N (r ^ E) := Fintype.card_fin _
  have hqN : r ^ E ≤ p.N (r ^ E) := Nat.le_self_pow (Nat.pow_pos p.D_pos).ne' _
  have hNm : p.N (r ^ E) ≤ p.rowSize E r := hN.symm.trans_le (Nat.le_self_pow p.B_pos.ne' _)
  have hQ : Fintype.card (Geo.Grid E r) = r ^ E := Geo.card_grid E r
  obtain ⟨f, hlocal, hlists⟩ := exists_maps p.D_pos (Nat.zero_lt_of_lt hr)
    (by rw [hE] : r ^ E = r ^ (1000 * p.D * e)) p.uniform_width (hcount.trans_le (hq.trans hqN))
    (Fintype.card_fin p.D) hN hQ (T.indices p.h) hpos
  refine ⟨{
    f := f
    isLocal := hlocal
    lists := hlists
    logb_listBound := by
      rw [hN]
      exact logb_listBound_lt p.D_pos hq₁
    listBound_pos := Nat.pow_pos (Nat.zero_lt_of_lt hq₁)
    hitLoss_le := (hlarge.trans (hq.trans hqN)).trans_eq hN.symm
    one_lt_base := hr
    pow_le_base := hu
    qRoot_pow := by
      rw [← Nat.pow_mul, hE]
      congr 1
      ring
    card_values := hQ
    card_letters := hN
    one_lt_card_letters := (hq₁.trans_le hqN).trans_eq hN.symm
    one_lt_rowSize := hq₁.trans_le (hqN.trans hNm)
    rowSize_eq := by
      rw [Params.rowSize, hN, Params.N, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc E]
    card_words := by
      rw [Fintype.card_fin p.D, ← Nat.pow_mul, Nat.mul_comm p.B p.d, ← p.D_mul]
    distance_vectors_le := (distance_vectors_le hr hrE hcost).trans (hqN.trans hNm)
  }⟩

end SixCycle
