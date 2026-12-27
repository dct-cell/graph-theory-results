module

public import SixCycle.Blocks
public import SixCycle.Decoder
public import SixCycle.SpareBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SixCycle.Entropy

/-!
# Families of closed sets

Let `common A` be the intersection of the members of a family `A` of sets of positions. We are given
a family `initial` of sets that are closed for level `0`. Let `A` be a subfamily such that the set
`P` of rows contained in `common A` has `t * h` elements. We look for an admissible pair `(P, L)`
such that `cover L` is not much larger than `common A`. If the letters in `cover L` are given, then
every other block of level `t` should still have positive entropy.

The main result `exists_finalFamily` provides one family `final` for all `A`. It has few members,
and they are closed for level `t`. For `L` we take all blocks of level `t` in the intersection of
some members of `final`. So for every block of level `t` outside `L` some closed set contains
`cover L` but not this block.

The family `final` is constructed level by level by means of `exists_nextFamily`. In each step a
subfamily of the old family gives a subfamily of the new one whose intersection contains the same
blocks of the old level (`NextFamily.exists_subfamily`). By omitting suitable spare blocks we
achieve that the maps `π_u` assign `P` to all other blocks of the old level, as required for an
admissible pair.
-/

@[expose] public section

open Finset

namespace SixCycle

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]

/-- The intersection of the members of a family. For the empty family it is the set of all
positions. -/
def common (A : Family Ω) : Finset Ω :=
  univ.filter fun i => ∀ Z ∈ A, i ∈ Z

theorem mem_common {A : Family Ω} {i : Ω} : i ∈ common A ↔ ∀ Z ∈ A, i ∈ Z := by
  simp only [common, mem_filter, mem_univ, true_and]

theorem subset_common {A : Family Ω} {v : Finset Ω} : v ⊆ common A ↔ ∀ Z ∈ A, v ⊆ Z :=
  ⟨fun h Z hZ _ hi => mem_common.1 (h hi) Z hZ, fun h _ hi => mem_common.2 fun Z hZ => h Z hZ hi⟩

theorem common_subset {A : Family Ω} {Z : Finset Ω} (hZ : Z ∈ A) : common A ⊆ Z :=
  fun _ hi => mem_common.1 hi Z hZ

/-- The family `final` serves all subfamilies of `initial` for the level `t`. It has at most `n ^ 2`
members, where `n` is the number of blocks of level `t`, and they are closed. Let `A` be a nonempty
subfamily of `initial`, and let `P` be the set of rows contained in `common A`. If `P` has `t * h`
elements and is not the set of all rows, then there is an admissible pair `(P, L)` with the
following two properties. The set `cover L` has at most `B` positions outside `common A`, where `B`
is the size of a row. For every `v ∈ indices P \ L` some member of `final` contains `cover L` but
not `v`. -/
structure FinalFamily {d R : ℕ} (T : Partitions Ω d R) (f : Rank Ω) (h t : ℕ)
    (dec : Decoder Ω) (initial final : Family Ω) : Prop where
  count : final.card ≤ (numBlocks d t) ^ 2
  closed : ∀ Z ∈ final, Closed f (T.blocks t) (1 / (numBlocks d t : ℝ) ^ 2) Z
  realize : ∀ (A P : Family Ω), A ⊆ initial → A.Nonempty →
    inside (T.blocks 0) (common A) = P → T.IsRowSet h P → levelOf h P = t →
    P ≠ T.blocks 0 →
    ∃ L, T.Admissible h dec P L ∧ (cover L \ common A).card ≤ blockSize d R 0 ∧
      ∀ v ∈ T.indices h P \ L, ∃ Z ∈ final, cover L ⊆ Z ∧ ¬ v ⊆ Z

/-! ### From one level to the next -/

namespace NextFamily

variable {P C family A B : Family Ω} {f : Rank Ω} {n c W w : ℕ}

/-- For every block `u ∈ P` that is not contained in `common A` we choose some `Z ∈ A` that does not
contain `u`, and we take the spare blocks `v` of `(Z, u)`. Together with the sets `m.without Z v`
they form an `OmitData`. Its set `base` is the intersection of the sets `m.star Z` with `Z ∈ A`. -/
theorem exists_omitData (m : NextFamily f P C family n c) (hP : EqualParts P n W)
    (hC : EqualParts C (n ^ 20) w) (hA : A ⊆ family) (hne : A.Nonempty) :
    ∃ a : OmitData P C c, a.base = common (A.image m.star) ∧
      (∀ u : ↥P, u ∈ a.active ↔ ¬ u.val ⊆ common A) ∧
      ∀ u ∈ a.active, ∀ i, ∃ Z ∈ A, ∃ v ∈ m.selected, m.without Z v = a.without u i := by
  classical
  have h₁ (u : ↥P) : ∃ Z ∈ A, ¬ u.val ⊆ common A → ¬ u.val ⊆ Z := by
    by_cases hu : ∀ Z ∈ A, u.val ⊆ Z
    · exact hne.imp fun Z hZ => ⟨hZ, fun h => (h (subset_common.2 hu)).elim⟩
    · push Not at hu
      obtain ⟨Z, hZ, hu⟩ := hu
      exact ⟨Z, hZ, fun _ => hu⟩
  choose Z hZ hZu using h₁
  have h₂ (u : ↥P) : ∃ g : Fin c → Finset Ω, ¬ u.val ⊆ common A →
      Function.Injective g ∧ ∀ i, g i ∈ m.spare (Z u) u.val := by
    by_cases hu : u.val ⊆ common A
    · exact ⟨fun _ => ∅, fun h => (h hu).elim⟩
    · let e := (equivFinOfCardEq (m.card_spare _ (hA (hZ u)) _ u.2 (hZu u hu))).symm
      exact ⟨fun i => (e i).val, fun _ =>
        ⟨Subtype.val_injective.comp e.injective, fun i => (e i).2⟩⟩
  choose spare hspare using h₂
  have hmem {u : ↥P} (hu : ¬ u.val ⊆ common A) (i : Fin c) :
      spare u i ∈ inside C u.val ∧ spare u i ∈ m.selected :=
    mem_inter.1 (m.spare_subset _ (hA (hZ u)) _ u.2 (hZu u hu) ((hspare u hu).2 i))
  -- different pairs `(u, i)` give different blocks, since the blocks in `P` are disjoint
  have hinj {u v : ↥P} (hu : ¬ u.val ⊆ common A) (hv : ¬ v.val ⊆ common A) {i j : Fin c}
      (h : spare u i = spare v j) : (u, i) = (v, j) := by
    obtain ⟨hi, hiu⟩ := mem_filter.1 (hmem hu i).1
    obtain rfl : u = v := by
      by_contra huv
      obtain ⟨a, ha⟩ := card_pos.1 (hC.pos.trans_eq (hC.width _ hi).symm)
      exact disjoint_left.1 (hP.disj _ u.2 _ v.2 (Subtype.coe_ne_coe.2 huv)) (hiu ha)
        ((mem_filter.1 (hmem hv j).1).2 (h ▸ ha))
    rw [(hspare u hu).1 h]
  refine ⟨{
    base := common (A.image m.star)
    active := univ.filter fun u => ¬ u.val ⊆ common A
    without := fun u i => m.without (Z u) (spare u i)
    spare := spare
    spare_mem := fun u hu i => (hmem (mem_filter.1 hu).2 i).1
    spare_subset_base := fun u hu i => subset_common.2 <| forall_mem_image.2 fun V hV =>
      m.subset_star V (hA hV) _ (hmem (mem_filter.1 hu).2 i).2
    not_subset_without := fun u hu i =>
      have hu := (mem_filter.1 hu).2
      m.not_subset_without _ (hA (hZ u)) _ u.2 (hZu u hu) _ ((hspare u hu).2 i)
    subset_without := fun u hu i v hv j h =>
      have hu := (mem_filter.1 hu).2
      have hv := (mem_filter.1 hv).2
      m.subset_without _ (hA (hZ v)) _ (hmem hv j).2 _ (hmem hu i).2 fun e => h (hinj hu hv e) },
    rfl, fun u => mem_filter.trans (and_iff_right (mem_univ u)), fun u hu i => ?_⟩
  exact ⟨Z u, hZ u, spare u i, (hmem (mem_filter.1 hu).2 i).2, rfl⟩

/-- Every nonempty subfamily `A` of the old family gives a nonempty subfamily `B` of the new one
with the following properties. The set `common B` contains the same blocks of `P` as `common A`. If
a block `u ∈ P` is not contained in it, then the map `dec u` assigns `Q` to the set of all blocks of
`C` contained in `u` and in `common B`. -/
theorem exists_subfamily (m : NextFamily f P C family n c) (hP : EqualParts P n W)
    (hC : EqualParts C (n ^ 20) w) {rowSets : Finset (Family Ω)}
    {dec : Finset Ω → Family Ω → Family Ω} (hdec : OmitData.Works P C rowSets c dec)
    {Q : Family Ω} (hQ : Q ∈ rowSets) (hA : A ⊆ family) (hne : A.Nonempty) :
    ∃ B ⊆ m.sets, B.Nonempty ∧ A.image m.star ⊆ B ∧
      (∀ u ∈ P, u ⊆ common B ↔ u ⊆ common A) ∧
      ∀ u ∈ P, ¬ u ⊆ common A → dec u (inside (inside C u) (common B)) = Q := by
  classical
  obtain ⟨a, hbase, hactive, hwithout⟩ := m.exists_omitData hP hC hA hne
  obtain ⟨σ, hσ⟩ := hdec Q hQ a
  have hchosen {S : Finset Ω} (hS : S ∈ a.chosen σ) :
      ∃ Z ∈ A, ∃ v ∈ m.selected, m.without Z v = S := by
    obtain ⟨u, hu, i, _, rfl⟩ := OmitData.mem_chosen.1 hS
    exact hwithout u hu i
  have hmeet : common (A.image m.star ∪ a.chosen σ) = a.meet σ := by
    ext i
    rw [mem_common, OmitData.mem_meet, hbase, mem_common]
    exact forall_mem_union
  refine ⟨A.image m.star ∪ a.chosen σ, union_subset ?_ ?_,
    (hne.image _).mono subset_union_left, subset_union_left, ?_, ?_⟩
  · exact image_subset_iff.2 fun Z hZ => m.star_mem Z (hA hZ)
  · intro S hS
    obtain ⟨Z, hZ, v, hv, rfl⟩ := hchosen hS
    exact m.without_mem _ (hA hZ) _ hv
  · intro u hu
    rw [subset_common, subset_common]
    refine ⟨fun h Z hZ => ((m.star_extends Z (hA hZ)).subset_iff u hu).1
      (h _ (mem_union_left _ (mem_image_of_mem _ hZ))), fun h S hS => ?_⟩
    rcases mem_union.1 hS with hS | hS
    · obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hS
      exact (h Z hZ).trans (m.star_extends Z (hA hZ)).subset
    · obtain ⟨Z, hZ, v, hv, rfl⟩ := hchosen hS
      exact (h Z hZ).trans (m.without_extends Z (hA hZ) v hv).subset
  · intro u hu h
    rw [hmeet]
    exact hσ ⟨u, hu⟩ ((hactive _).2 h)

private theorem growth_bound (hn : 100 ≤ n) (D : ℝ) (hD : 0 ≤ D) :
    (n : ℝ) ^ 2 * (3 / (n : ℝ) ^ 10 * D) + D / ((n ^ 20 : ℕ) : ℝ) ≤ D / n := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hpow : (4 : ℝ) ≤ (n : ℝ) ^ 7 :=
    le_trans (by norm_num : (4 : ℝ) ≤ 100 ^ 7) (pow_le_pow_left₀ (by norm_num) hn' _)
  rw [Nat.cast_pow]
  calc
    _ ≤ (n : ℝ) ^ 2 * (3 / (n : ℝ) ^ 10 * D) + D / (n : ℝ) ^ 8 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_right₀ (by linarith) (by decide)))
    _ = 4 * D / (n : ℝ) ^ 8 := by field_simp; ring
    _ ≤ _ := by
      rw [show (n : ℝ) ^ 8 = (n : ℝ) ^ 7 * n by ring, div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ hn₀.le
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hpow hD).trans_eq (mul_comm _ _)

/-- The intersection becomes only slightly larger. Let `D = |Ω|`, and let `B` contain the sets
`m.star Z` for all `Z ∈ A`. Then every position in `common B` but not in `common A` belongs to one
of the at most `n ^ 2` sets `m.star Z \ Z`, and each of these sets has at most `3 * D / n ^ 10`
elements. Together these are at most `D / n - D / n ^ 20` positions. We state this for the positions
outside a set `S`. -/
theorem card_common_sdiff_le (m : NextFamily f P C family n c) (S : Finset Ω) (hn : 100 ≤ n)
    (hcard : family.card ≤ n ^ 2) (hA : A ⊆ family) (hB : A.image m.star ⊆ B) :
    ((common B \ S).card : ℝ) + Fintype.card Ω / ((n ^ 20 : ℕ) : ℝ) ≤
      ((common A \ S).card : ℝ) + Fintype.card Ω / (n : ℝ) := by
  have hsub : common B \ S ⊆ (common A \ S) ∪ A.biUnion fun Z => m.star Z \ Z := by
    intro i hi
    obtain ⟨hi, hiS⟩ := mem_sdiff.1 hi
    by_cases h : ∀ Z ∈ A, i ∈ Z
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_common.2 h, hiS⟩)
    · push Not at h
      obtain ⟨Z, hZ, hiZ⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨Z, hZ, mem_sdiff.2
        ⟨mem_common.1 hi _ (hB (mem_image_of_mem _ hZ)), hiZ⟩⟩)
  have h₁ : ((common B \ S).card : ℝ) ≤
      (common A \ S).card + ∑ Z ∈ A, ((m.star Z \ Z).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have h₂ : ∑ Z ∈ A, ((m.star Z \ Z).card : ℝ) ≤
      (n : ℝ) ^ 2 * (3 / (n : ℝ) ^ 10 * Fintype.card Ω) := by
    refine (sum_le_card_nsmul _ _ _ fun Z hZ => (m.star_extends Z (hA hZ)).card_sdiff_le).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hA).trans hcard)
      (by positivity)
  have h₃ := growth_bound hn (Fintype.card Ω) (Nat.cast_nonneg _)
  linarith

end NextFamily

/-! ### Blocks of different levels -/

namespace Partitions

variable {d R h t j : ℕ} {T : Partitions Ω d R} {X Y : Finset Ω} {P : Family Ω} {dec : Decoder Ω}

/-- A block of level `j < R` is contained in `X` if and only if this holds for all blocks of level
`j + 1` in it. -/
theorem subset_iff_forall_inside (T : Partitions Ω d R) (hj : j < R) {u : Finset Ω}
    (hu : u ∈ T.blocks j) (X : Finset Ω) :
    u ⊆ X ↔ ∀ v ∈ inside (T.blocks (j + 1)) u, v ⊆ X := by
  refine ⟨fun h _ hv => (mem_filter.1 hv).2.trans h, fun h i hi => ?_⟩
  rw [← (T.refines j hj).part u hu] at hi
  obtain ⟨v, hv, hiv⟩ := mem_biUnion.1 hi
  exact h v hv hiv

/-- If `X` and `Y` contain the same blocks of level `t`, then they contain the same blocks of every
level `j ≤ t`. -/
theorem subset_iff_of_le (ht : t ≤ R) (same : ∀ u ∈ T.blocks t, u ⊆ X ↔ u ⊆ Y) (hj : j ≤ t)
    (u : Finset Ω) (hu : u ∈ T.blocks j) : u ⊆ X ↔ u ⊆ Y := by
  induction hj with
  | refl => exact same u hu
  | @step t _ ih =>
    refine ih (by omega) fun a ha => ?_
    rw [T.subset_iff_forall_inside ht ha, T.subset_iff_forall_inside ht ha]
    exact forall₂_congr fun v hv => same v (mem_filter.1 hv).1

theorem inside_rows_congr (ht : t ≤ R) (same : ∀ u ∈ T.blocks t, u ⊆ X ↔ u ⊆ Y) :
    inside (T.blocks 0) X = inside (T.blocks 0) Y :=
  filter_congr (subset_iff_of_le ht same (Nat.zero_le t))

theorem Reads.congr (hr : T.Reads dec P t Y) (ht : t ≤ R)
    (same : ∀ u ∈ T.blocks t, u ⊆ X ↔ u ⊆ Y) : T.Reads dec P t X := by
  intro l hl u hu hX
  have h : inside (inside (T.blocks (l + 1)) u) X = inside (inside (T.blocks (l + 1)) u) Y :=
    filter_congr fun v hv => subset_iff_of_le ht same hl v (mem_filter.1 hv).1
  rw [h]
  exact hr l hl u hu fun hY => hX ((subset_iff_of_le ht same hl.le u hu).2 hY)

/-- If one can read off `P` from `Y` in the blocks of level less than `t`, if `X` contains the same
blocks of level `t`, and if one can read off `P` from `X` in the blocks of level `t`, then one can
read off `P` from `X` in all blocks of level at most `t`. -/
theorem Reads.succ (hr : T.Reads dec P t Y) (ht : t ≤ R)
    (same : ∀ u ∈ T.blocks t, u ⊆ X ↔ u ⊆ Y)
    (h : ∀ u ∈ T.blocks t, ¬ u ⊆ Y → dec t u (inside (inside (T.blocks (t + 1)) u) X) = P) :
    T.Reads dec P (t + 1) X := by
  intro l hl u hu hX
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl | rfl
  · exact hr.congr ht same l hl u hu hX
  · exact h u hu fun hY => hX ((same u hu).2 hY)

/-- Let `X` be the intersection of some members of `final`. Suppose that `P` is the set of rows
contained in `X` and has level `t`, that it is not the set of all rows, and that one can read off
`P` in all blocks of level less than `t` that are not contained in `X`. Then the blocks of level `t`
in `X` form a set `L` as in `FinalFamily`. If `X` has at most `b` positions outside `S`, then so has
`cover L`. -/
theorem exists_admissible {A final : Family Ω} {S : Finset Ω} {b : ℕ} (ht : levelOf h P ≤ R)
    (hP : T.IsRowSet h P) (hne : P ≠ T.blocks 0) (hA : A ⊆ final)
    (hrows : inside (T.blocks 0) (common A) = P)
    (hr : T.Reads dec P (levelOf h P) (common A)) (hcard : (common A \ S).card ≤ b) :
    ∃ L, T.Admissible h dec P L ∧ (cover L \ S).card ≤ b ∧
      ∀ v ∈ T.indices h P \ L, ∃ Z ∈ final, cover L ⊆ Z ∧ ¬ v ⊆ Z := by
  let L := inside (T.blocks (levelOf h P)) (common A)
  have hL : cover L ⊆ common A := biUnion_subset.2 fun u hu => (mem_filter.1 hu).2
  have same (u : Finset Ω) (hu : u ∈ T.blocks (levelOf h P)) : u ⊆ cover L ↔ u ⊆ common A :=
    ⟨fun h => h.trans hL, fun h => subset_cover_of_mem (mem_filter.2 ⟨hu, h⟩)⟩
  refine ⟨L, ⟨hP, filter_subset _ _, (inside_rows_congr ht same).trans hrows, hr.congr ht same⟩,
    (card_le_card (sdiff_subset_sdiff hL (Subset.refl _))).trans hcard, fun v hv => ?_⟩
  obtain ⟨hv, hvL⟩ := mem_sdiff.1 hv
  have h : ¬ v ⊆ common A := by
    intro h
    rcases mem_insert.1 hv with rfl | hv
    · exact hne (hrows.symm.trans (filter_true_of_mem fun u _ => (subset_univ u).trans h))
    · exact hvL (mem_filter.2 ⟨hv, h⟩)
  rw [subset_common] at h
  push Not at h
  obtain ⟨Z, hZ, hvZ⟩ := h
  exact ⟨Z, hA hZ, hL.trans (common_subset hZ), hvZ⟩

end Partitions

/-! ### The families for all levels -/

section Stages

variable {d R h t c : ℕ} {T : Partitions Ω d R} {f : Rank Ω} {dec : Decoder Ω}
  {initial family : Family Ω} {rowSets : Finset (Family Ω)}

/-- The properties of the family for level `t`. Let `n` be the number of blocks of level `t`, and
let `D = |Ω|`. For every nonempty subfamily `A` of `initial` such that the set `P` of rows contained
in `common A` belongs to `rowSets` there is a nonempty subfamily `B` of `family`. The set `common B`
contains the same rows, one can read off `P` in all blocks of level less than `t` that are not
contained in it, and it has at most `D / d - D / n` positions outside `common A`. Here `D / d` is
the size of a row. -/
structure Stage (T : Partitions Ω d R) (f : Rank Ω) (rowSets : Finset (Family Ω))
    (dec : Decoder Ω) (initial family : Family Ω) (t : ℕ) : Prop where
  count : family.card ≤ (numBlocks d t) ^ 2
  closed : ∀ Z ∈ family, Closed f (T.blocks t) (1 / (numBlocks d t : ℝ) ^ 2) Z
  subfamily : ∀ (A P : Family Ω), A ⊆ initial → A.Nonempty →
    inside (T.blocks 0) (common A) = P → P ∈ rowSets →
    ∃ B ⊆ family, B.Nonempty ∧ inside (T.blocks 0) (common B) = P ∧
      T.Reads dec P t (common B) ∧
      ((common B \ common A).card : ℝ) + Fintype.card Ω / (numBlocks d t : ℝ) ≤ blockSize d R 0

private theorem numBlocks_zero (d : ℕ) : numBlocks d 0 = d := by simp [numBlocks]

private theorem numBlocks_succ (d t : ℕ) : numBlocks d (t + 1) = numBlocks d t ^ 20 := by
  rw [numBlocks, numBlocks, pow_succ, pow_mul]

private theorem le_numBlocks (d t : ℕ) : d ≤ numBlocks d t :=
  Nat.le_self_pow (Nat.pow_pos (by decide)).ne' d

/-- The family `initial` has these properties for `t = 0`, with `B = A`. -/
theorem Stage.zero (hd : 0 < d) (hcard : initial.card ≤ d ^ 2)
    (hclosed : ∀ Z ∈ initial, Closed f (T.blocks 0) (1 / (d : ℝ) ^ 2) Z) :
    Stage T f rowSets dec initial initial 0 := by
  refine ⟨by rwa [numBlocks_zero], by rwa [numBlocks_zero], fun A P hA hne hP _ =>
    ⟨A, hA, hne, hP, fun _ hl => (Nat.not_lt_zero _ hl).elim, ?_⟩⟩
  rw [Finset.sdiff_self, card_empty, Nat.cast_zero, zero_add, (T.equal 0 (Nat.zero_le R)).size,
    Nat.cast_mul, numBlocks_zero, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hd.ne')]

theorem Stage.succ (s : Stage T f rowSets dec initial family t) (hd : 100 ≤ d) (ht : t < R)
    (m : NextFamily f (T.blocks t) (T.blocks (t + 1)) family (numBlocks d t) c)
    (hdec : OmitData.Works (T.blocks t) (T.blocks (t + 1)) rowSets c (dec t)) :
    Stage T f rowSets dec initial m.sets (t + 1) := by
  have hC := T.equal (t + 1) ht
  rw [numBlocks_succ] at hC
  refine ⟨by rw [numBlocks_succ]; exact m.count, by rw [numBlocks_succ]; exact m.closed, ?_⟩
  intro A P hA hne hrows hP
  obtain ⟨B, hB, hBne, hBrows, hreads, hcard⟩ := s.subfamily A P hA hne hrows hP
  obtain ⟨E, hE, hEne, hstar, hsame, hEdec⟩ :=
    m.exists_subfamily (T.equal t ht.le) hC hdec hP hB hBne
  refine ⟨E, hE, hEne, (Partitions.inside_rows_congr ht.le hsame).trans hBrows,
    hreads.succ ht.le hsame hEdec, ?_⟩
  rw [numBlocks_succ]
  exact (m.card_common_sdiff_le _ (hd.trans (le_numBlocks d t)) s.count hB hstar).trans hcard

theorem exists_stage (hd : 100 ≤ d) (ht : t ≤ R) (hc : 8 * c ≤ d ^ 5)
    (hdec : ∀ j < R, OmitData.Works (T.blocks j) (T.blocks (j + 1)) rowSets c (dec j))
    (hcard : initial.card ≤ d ^ 2)
    (hclosed : ∀ Z ∈ initial, Closed f (T.blocks 0) (1 / (d : ℝ) ^ 2) Z) :
    ∃ family, Stage T f rowSets dec initial family t := by
  induction t with
  | zero => exact ⟨_, .zero (by omega) hcard hclosed⟩
  | succ t ih =>
    obtain ⟨family, s⟩ := ih (Nat.le_of_succ_le ht)
    have hn := le_numBlocks d t
    have hC := T.equal (t + 1) ht
    rw [numBlocks_succ] at hC
    obtain ⟨m⟩ := exists_nextFamily f (hd.trans hn) (hc.trans (Nat.pow_le_pow_left hn 5))
      (T.equal t (Nat.le_of_succ_le ht)) hC (T.refines t ht) s.count s.closed
    exact ⟨m.sets, s.succ hd ht m (hdec t ht)⟩

/-- Let `initial` be a family of at most `d ^ 2` sets that are closed for level `0`, and let the
maps `π_u` have the property `OmitData.Works` for all levels, with `c ≤ d ^ 5 / 8` spare blocks.
Then for every level `t ≤ R` there is a family as in `FinalFamily`. -/
theorem exists_finalFamily (hd : 100 ≤ d) (ht : t ≤ R) (hc : 8 * c ≤ d ^ 5)
    (hdec : ∀ j < R, OmitData.Works (T.blocks j) (T.blocks (j + 1)) (T.rowSets h) c (dec j))
    (hcard : initial.card ≤ d ^ 2)
    (hclosed : ∀ Z ∈ initial, Closed f (T.blocks 0) (1 / (d : ℝ) ^ 2) Z) :
    ∃ final, FinalFamily T f h t dec initial final := by
  classical
  obtain ⟨final, s⟩ := exists_stage hd ht hc hdec hcard hclosed
  refine ⟨final, s.count, s.closed, ?_⟩
  rintro A P hA hne hrows hP rfl hall
  obtain ⟨B, hB, _, hBrows, hreads, hB'⟩ := s.subfamily A P hA hne hrows
    (mem_filter.2 ⟨mem_powerset.2 hP.1, hP⟩)
  refine Partitions.exists_admissible ht hP hall hB hBrows hreads ?_
  exact_mod_cast (le_add_of_nonneg_right (by positivity)).trans hB'

end Stages

end SixCycle
