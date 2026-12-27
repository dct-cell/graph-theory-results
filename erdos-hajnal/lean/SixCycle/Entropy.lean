module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import SixCycle.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entropy of a set of words

Let `W` be a nonempty set of words, and let `x` be a random element of `W`. For a set `S` of
positions let `entropy W S` be the entropy of the restriction of `x` to `S`, with logarithms to the
base `|α|`. This function of `S` is monotone and submodular, and it is at most `|S|`. So it is a
`Rank`, which is called `entropyRank W`.

After the usual rules for the conditional entropy `f.cond U Z = f (Z ∪ U) - f Z` we prove two
results. By `exists_closed` every set of positions is contained in a closed set whose entropy is
only slightly larger. By `exists_spreadWords` we can fix the letters in a few positions such that
the remaining words of a large set `W` are spread out on the other positions. This property is
called `SpreadWords`, and the last part contains the bounds for the entropy that follow from it.
-/

@[expose] public section

open Finset Real

namespace SixCycle

variable {Ω α : Type}

/-! ### Words that agree on a set of positions -/

/-- The restriction of a word to a set of positions. -/
def restrictTo (S : Finset Ω) (x : Ω → α) : S → α := fun i => x i

/-- The words in `W` that agree with `x` on `S`. -/
def fiber [DecidableEq α] (W : Finset (Ω → α)) (S : Finset Ω) (x : Ω → α) :=
  W.filter fun y => restrictTo S y = restrictTo S x

variable {W : Finset (Ω → α)} {S T : Finset Ω} {x y : Ω → α}

/-- Two words have the same restriction to `S` if and only if they have the same letters on `S`. -/
theorem restrictTo_eq : restrictTo S x = restrictTo S y ↔ ∀ i ∈ S, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

/-- Two words with the same restriction to `T` have the same restriction to every subset of `T`. -/
theorem restrictTo_mono (hst : S ⊆ T) (he : restrictTo T x = restrictTo T y) :
    restrictTo S x = restrictTo S y :=
  restrictTo_eq.mpr fun i hi => restrictTo_eq.mp he i (hst hi)

variable [DecidableEq α]

/-- The set `fiber W S x` consists of the words in `W` with the same restriction to `S` as `x`. -/
theorem mem_fiber : y ∈ fiber W S x ↔ y ∈ W ∧ restrictTo S y = restrictTo S x :=
  mem_filter

theorem self_mem_fiber (hx : x ∈ W) (S : Finset Ω) : x ∈ fiber W S x :=
  mem_fiber.mpr ⟨hx, rfl⟩

theorem fiber_anti (hst : S ⊆ T) (W : Finset (Ω → α)) (x : Ω → α) :
    fiber W T x ⊆ fiber W S x :=
  monotone_filter_right _ fun _ _ he => restrictTo_mono hst he

theorem fiber_congr (h : restrictTo S x = restrictTo S y) (W : Finset (Ω → α)) :
    fiber W S x = fiber W S y := by
  simp only [fiber, h]

theorem fiber_empty (W : Finset (Ω → α)) (x : Ω → α) : fiber W ∅ x = W := by
  ext y
  simp [mem_fiber, restrictTo_eq]

theorem fiber_univ [Fintype Ω] (hx : x ∈ W) : fiber W univ x = {x} := by
  ext y
  simp only [mem_fiber, restrictTo_eq, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (mem_univ i), by
    rintro rfl
    exact ⟨hx, fun _ _ => rfl⟩⟩

theorem fiber_fiber [DecidableEq Ω] (hy : y ∈ fiber W S x) (T : Finset Ω) :
    fiber (fiber W S x) T y = fiber W (S ∪ T) y := by
  have he := (mem_fiber.mp hy).2
  ext z
  simp only [mem_fiber, ← he, restrictTo_eq, mem_union]
  grind

theorem card_fiber_pos (hx : x ∈ W) (S : Finset Ω) : (0 : ℝ) < #(fiber W S x) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem_fiber hx S⟩)

/-! ### The entropy -/

/-- The entropy of the restriction to `S` of a random element of `W`, with logarithms to the base
`|α|`. The restriction of a word `x ∈ W` has probability `|fiber W S x| / |W|`. -/
noncomputable def entropy [Fintype α] (W : Finset (Ω → α)) (S : Finset Ω) : ℝ :=
  logb (Fintype.card α) #W - (∑ x ∈ W, logb (Fintype.card α) #(fiber W S x)) / #W

/-- If the sum of `g` over every fiber is at most the size of the fiber, then the sum of `g` over
`W` is at most `|W|`. -/
theorem sum_le_card_of_fiber {g : (Ω → α) → ℝ} (S : Finset Ω)
    (h : ∀ x ∈ W, ∑ y ∈ fiber W S x, g y ≤ #(fiber W S x)) : ∑ x ∈ W, g x ≤ #W := by
  have hm : ∀ x ∈ W, restrictTo S x ∈ W.image (restrictTo S) := fun _ => mem_image_of_mem _
  rw [← sum_fiberwise_of_maps_to hm, card_eq_sum_card_image (restrictTo S) W, Nat.cast_sum]
  exact sum_le_sum (forall_mem_image.mpr h)

/-- Suppose that the average of the quotients `f i / g i` over `s` is at most one. Since
`log u ≤ u - 1`, the sum of the logarithms of these quotients is at most zero. -/
theorem sum_logb_le_sum_logb {ι : Type*} {s : Finset ι} {b : ℝ} (hb : 1 < b) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) (h : ∑ i ∈ s, f i / g i ≤ #s) :
    ∑ i ∈ s, logb b (f i) ≤ ∑ i ∈ s, logb b (g i) := by
  have hlog : ∑ i ∈ s, log (f i) ≤ ∑ i ∈ s, log (g i) := by
    rw [← sub_nonpos, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, (f i / g i - 1) := sum_le_sum fun i hi => by
        rw [← log_div (hf i hi).ne' (hg i hi).ne']
        exact log_le_sub_one_of_pos (div_pos (hf i hi) (hg i hi))
      _ ≤ 0 := by simpa [sum_sub_distrib] using h
  simp only [logb, div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr (log_pos hb).le)

section Submodularity

variable [DecidableEq Ω]

/-- A sum over the different restrictions to `T` of the words in a fiber, written as a sum over the
words in the fiber. -/
theorem sum_fiber_div_card (W : Finset (Ω → α)) (S T : Finset Ω) (x : Ω → α) (g : (T → α) → ℝ) :
    ∑ y ∈ fiber W S x, g (restrictTo T y) / #(fiber W (S ∪ T) y) =
      ∑ z ∈ (fiber W S x).image (restrictTo T), g z := by
  rw [← sum_fiberwise_of_maps_to fun y hy => mem_image_of_mem (restrictTo T) hy]
  refine sum_congr rfl (forall_mem_image.mpr fun y hy => ?_)
  change ∑ v ∈ fiber (fiber W S x) T y, _ = _
  have hpos := card_fiber_pos (mem_fiber.mp hy).1 (S ∪ T)
  rw [fiber_fiber hy, sum_eq_card_nsmul (b := g (restrictTo T y) / #(fiber W (S ∪ T) y)),
    nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  intro v hv
  have he := (mem_fiber.mp hv).2
  rw [fiber_congr he, restrictTo_mono subset_union_right he]

theorem sum_card_fiber_div_le (W : Finset (Ω → α)) (S T : Finset Ω) (x : Ω → α) :
    ∑ y ∈ fiber W S x, (#(fiber W T y) : ℝ) / #(fiber W (S ∪ T) y) ≤ #(fiber W (S ∩ T) x) := by
  calc
    _ = ∑ z ∈ (fiber W S x).image (restrictTo T), (#{v ∈ W | restrictTo T v = z} : ℝ) :=
      sum_fiber_div_card W S T x fun z => #{v ∈ W | restrictTo T v = z}
    _ = #{v ∈ W | restrictTo T v ∈ (fiber W S x).image (restrictTo T)} := by
      rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ _ := by
      refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
      obtain ⟨hv, hz⟩ := mem_filter.mp hv
      obtain ⟨y, hy, he⟩ := mem_image.mp hz
      exact mem_fiber.mpr ⟨hv, (restrictTo_mono inter_subset_right he.symm).trans
        (restrictTo_mono inter_subset_left (mem_fiber.mp hy).2)⟩

/-- For a word `y ∈ W` and a set `U` of positions let `p(U)` be the probability that a random word
in `W` agrees with `y` on `U`. The average of `p(S) * p(T) / (p(S ∩ T) * p(S ∪ T))` over all
`y ∈ W` is at most one. -/
theorem sum_submodular_le (W : Finset (Ω → α)) (S T : Finset Ω) :
    ∑ y ∈ W, ((#(fiber W S y) : ℝ) * #(fiber W T y)) /
      (#(fiber W (S ∩ T) y) * #(fiber W (S ∪ T) y)) ≤ #W := by
  refine sum_le_card_of_fiber S fun x hx => ?_
  calc
    _ = (#(fiber W S x) : ℝ) / #(fiber W (S ∩ T) x) *
        ∑ y ∈ fiber W S x, (#(fiber W T y) : ℝ) / #(fiber W (S ∪ T) y) := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have he := (mem_fiber.mp hy).2
      rw [fiber_congr he, fiber_congr (restrictTo_mono inter_subset_left he), mul_div_mul_comm]
    _ ≤ (#(fiber W S x) : ℝ) / #(fiber W (S ∩ T) x) * #(fiber W (S ∩ T) x) := by
      gcongr
      exact sum_card_fiber_div_le W S T x
    _ = _ := div_mul_cancel₀ _ (card_fiber_pos hx _).ne'

/-- With `p(U)` as in `sum_submodular_le`, the average of `p(S) / (l * p(S ∪ T))` is at most one, if
the letters on `S` leave at most `l` possible restrictions to `T`. -/
theorem sum_conditional_le {l : ℕ} (hl : 0 < l)
    (h : ∀ x ∈ W, #((fiber W S x).image (restrictTo T)) ≤ l) :
    ∑ y ∈ W, (#(fiber W S y) : ℝ) / (l * #(fiber W (S ∪ T) y)) ≤ #W := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  refine sum_le_card_of_fiber S fun x hx => ?_
  calc
    _ = (#(fiber W S x) : ℝ) / l * ∑ y ∈ fiber W S x, 1 / (#(fiber W (S ∪ T) y) : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [fiber_congr (mem_fiber.mp hy).2, div_mul_div_comm, mul_one]
    _ = (#(fiber W S x) : ℝ) / l * #((fiber W S x).image (restrictTo T)) := by
      rw [sum_fiber_div_card W S T x fun _ => 1]
      simp
    _ ≤ (#(fiber W S x) : ℝ) / l * l := by
      gcongr
      exact h x hx
    _ = _ := div_mul_cancel₀ _ hl'.ne'

end Submodularity

variable [Fintype α]

theorem entropy_empty (hW : W.Nonempty) : entropy W ∅ = 0 := by
  have hw : (0 : ℝ) < #W := Nat.cast_pos.mpr (card_pos.mpr hW)
  simp only [entropy, fiber_empty, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hw.ne',
    sub_self]

theorem entropy_mono (ha : 1 < Fintype.card α) (hst : S ⊆ T) : entropy W S ≤ entropy W T := by
  unfold entropy
  gcongr with x hx
  · exact Nat.one_lt_cast.mpr ha
  · exact card_fiber_pos hx T
  · exact fiber_anti hst W x

variable [DecidableEq Ω]

theorem entropy_submod (ha : 1 < Fintype.card α) (W : Finset (Ω → α)) (S T : Finset Ω) :
    entropy W (S ∪ T) + entropy W (S ∩ T) ≤ entropy W S + entropy W T := by
  have hpos (S' : Finset Ω) : ∀ x ∈ W, (0 : ℝ) < #(fiber W S' x) := fun x hx => card_fiber_pos hx S'
  have hmul (S' T' : Finset Ω) :
      ∑ x ∈ W, logb (Fintype.card α) (#(fiber W S' x) * #(fiber W T' x)) =
        ∑ x ∈ W, logb (Fintype.card α) #(fiber W S' x) +
          ∑ x ∈ W, logb (Fintype.card α) #(fiber W T' x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => logb_mul (hpos S' x hx).ne' (hpos T' x hx).ne'
  have h := sum_logb_le_sum_logb (Nat.one_lt_cast.mpr ha)
    (fun x hx => mul_pos (hpos S x hx) (hpos T x hx))
    (fun x hx => mul_pos (hpos (S ∩ T) x hx) (hpos (S ∪ T) x hx)) (sum_submodular_le W S T)
  rw [hmul, hmul] at h
  have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg #W)
  rw [add_div, add_div] at h'
  unfold entropy
  linarith

/-- If the letters on `S` leave at most `l` possible restrictions to `T`, then the conditional
entropy on `T` is at most the logarithm of `l`. -/
theorem entropy_union_sub_le (ha : 1 < Fintype.card α) (hW : W.Nonempty) {l : ℕ} (hl : 0 < l)
    (h : ∀ x ∈ W, #((fiber W S x).image (restrictTo T)) ≤ l) :
    entropy W (S ∪ T) - entropy W S ≤ logb (Fintype.card α) l := by
  have hw : (0 : ℝ) < #W := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hsum := sum_logb_le_sum_logb (Nat.one_lt_cast.mpr ha) (fun x hx => card_fiber_pos hx S)
    (fun x hx => mul_pos hl' (card_fiber_pos hx (S ∪ T))) (sum_conditional_le hl h)
  rw [sum_congr rfl fun x hx => logb_mul (b := Fintype.card α) hl'.ne'
    (card_fiber_pos hx (S ∪ T)).ne', sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have h' := div_le_div_of_nonneg_right hsum hw.le
  rw [add_div, mul_div_cancel_left₀ _ hw.ne'] at h'
  unfold entropy
  linarith

theorem entropy_le_card (ha : 1 < Fintype.card α) (hW : W.Nonempty) (S : Finset Ω) :
    entropy W S ≤ #S := by
  have h := entropy_union_sub_le (S := ∅) (T := S) (l := Fintype.card α ^ #S) ha hW
    (Nat.pow_pos (Nat.zero_lt_of_lt ha)) fun x _ => by
      simpa using card_le_univ ((fiber W ∅ x).image (restrictTo S))
  rwa [empty_union, entropy_empty hW, sub_zero, Nat.cast_pow, logb_pow,
    logb_self_eq_one (Nat.one_lt_cast.mpr ha), mul_one] at h

/-- The entropy of a random element of a nonempty set `W` of words, as a function of the set of
positions. -/
noncomputable def entropyRank (W : Finset (Ω → α)) (hW : W.Nonempty) (ha : 1 < Fintype.card α) :
    Rank Ω where
  toFun := entropy W
  empty := entropy_empty hW
  mono := entropy_mono ha
  submod := entropy_submod ha W
  le_card := entropy_le_card ha hW

/-- The entropy on all positions is the logarithm of the number of words. -/
theorem entropyRank_univ [Fintype Ω] (hW : W.Nonempty) (ha : 1 < Fintype.card α) :
    entropyRank W hW ha univ = logb (Fintype.card α) #W := by
  change logb _ _ - _ = _
  rw [sum_eq_zero fun x hx => by rw [fiber_univ hx, card_singleton, Nat.cast_one, logb_one],
    zero_div, sub_zero]

/-- If the letters on `S` leave at most `l` possible restrictions to `T`, then the conditional
entropy on `T` is at most the logarithm of `l`. -/
theorem entropyRank_cond_le (hW : W.Nonempty) (ha : 1 < Fintype.card α) {l : ℕ} (hl : 0 < l)
    (hc : ∀ x ∈ W, #((fiber W S x).image (restrictTo T)) ≤ l) :
    (entropyRank W hW ha).cond T S ≤ logb (Fintype.card α) l :=
  entropy_union_sub_le ha hW hl hc

/-- If every restriction to `S` occurs in at most `|W| * |α| ^ (-c)` words of `W`, then the entropy
on `S` is at least `c`. -/
theorem le_entropyRank (hW : W.Nonempty) (ha : 1 < Fintype.card α) {c : ℝ}
    (h : ∀ x ∈ W, logb (Fintype.card α) #(fiber W S x) ≤ logb (Fintype.card α) #W - c) :
    c ≤ entropyRank W hW ha S := by
  have hs := sum_le_card_nsmul W _ _ h
  rw [nsmul_eq_mul, ← div_le_iff₀' (Nat.cast_pos.mpr (card_pos.mpr hW))] at hs
  change c ≤ logb _ _ - _
  linarith

/-! ### The conditional entropy -/

namespace Rank

variable (f : Rank Ω) {A B : Finset Ω}

theorem nonneg (A : Finset Ω) : 0 ≤ f A :=
  f.empty ▸ f.mono (empty_subset A)

theorem subadd (A B : Finset Ω) : f (A ∪ B) ≤ f A + f B :=
  (le_add_of_nonneg_right (f.nonneg (A ∩ B))).trans (f.submod A B)

/-- The conditional entropy on a set is at least the conditional entropy on a subset. -/
theorem cond_mono (h : A ⊆ B) (C : Finset Ω) : f.cond A C ≤ f.cond B C :=
  sub_le_sub_right (f.mono (union_subset_union_right h)) _

/-- The conditional entropy does not increase if more letters are given. -/
theorem cond_anti (h : A ⊆ B) (C : Finset Ω) : f.cond C B ≤ f.cond C A := by
  have h₁ := f.submod (A ∪ C) B
  have h₂ : f A ≤ f ((A ∪ C) ∩ B) := f.mono (subset_inter subset_union_left h)
  have h₃ : f (B ∪ C) ≤ f (A ∪ C ∪ B) := f.mono (by
    rw [union_comm B]; exact union_subset_union_left subset_union_right)
  unfold cond
  linarith

/-- The conditional entropy on `A` is at most `|A|`. -/
theorem cond_le_card (A B : Finset Ω) : f.cond A B ≤ #A := by
  unfold cond
  linarith [f.subadd B A, f.le_card A]

theorem cond_sdiff (A B : Finset Ω) : f.cond (A \ B) B = f.cond A B := by
  rw [cond, cond, union_sdiff_self_eq_union]

theorem cond_le_card_sdiff (A B : Finset Ω) : f.cond A B ≤ #(A \ B) :=
  (f.cond_sdiff A B).symm.trans_le (f.cond_le_card _ _)

theorem cond_of_subset (h : A ⊆ B) : f.cond B A = f B - f A := by
  rw [cond, union_eq_right.mpr h]

/-- The chain rule. -/
theorem chain (A B C : Finset Ω) : f.cond (A ∪ B) C = f.cond A C + f.cond B (C ∪ A) := by
  unfold cond
  rw [union_assoc]
  ring

/-- The conditional entropy is subadditive. -/
theorem cond_subadd (A B C : Finset Ω) : f.cond (A ∪ B) C ≤ f.cond A C + f.cond B C := by
  rw [f.chain]
  exact add_le_add_right (f.cond_anti subset_union_left B) _

end Rank

/-! ### Closed sets -/

/-- If the letters on a closed set `Z` are given, then the entropy on any set `U` is at least `η`
times the number of positions in `U` outside `Z`. -/
theorem Closed.lower {f : Rank Ω} {level : Finset (Finset Ω)} {η : ℝ} {Z : Finset Ω}
    (g : Closed f level η Z) (U : Finset Ω) : η * #(U \ Z) ≤ f.cond U Z := by
  rw [← f.cond_sdiff]
  exact g.ent _ sdiff_disjoint

/-- The weight of a set `Z` of positions. Every position in `Z` counts one, and every block that is
contained in `Z` counts its size `w` in addition. -/
def weight (level : Family Ω) (w : ℕ) (Z : Finset Ω) : ℕ := #Z + #(inside level Z) * w

theorem inside_mono (level : Family Ω) {Z T : Finset Ω} (h : Z ⊆ T) :
    inside level Z ⊆ inside level T :=
  monotone_filter_right _ fun _ _ hu => hu.trans h

theorem weight_add_card_le (level : Family Ω) (w : ℕ) {Z U : Finset Ω} (h : Disjoint U Z) :
    weight level w Z + #U ≤ weight level w (Z ∪ U) := by
  have h₁ := Nat.mul_le_mul_right w (card_le_card (inside_mono level
    (subset_union_left : Z ⊆ Z ∪ U)))
  unfold weight
  rw [card_union_of_disjoint h.symm]
  omega

theorem weight_add_width_le {level : Family Ω} (w : ℕ) {Z u : Finset Ω} (hu : u ∈ level)
    (h : ¬ u ⊆ Z) : weight level w Z + w ≤ weight level w (Z ∪ u) := by
  have hlt : inside level Z ⊂ inside level (Z ∪ u) :=
    (ssubset_iff_of_subset (inside_mono level subset_union_left)).mpr
      ⟨u, mem_filter.mpr ⟨hu, subset_union_right⟩, fun hZ => h (mem_filter.mp hZ).2⟩
  have h₁ := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (card_lt_card hlt))
  have h₂ : #Z ≤ #(Z ∪ u) := card_le_card subset_union_left
  rw [Nat.succ_mul] at h₁
  unfold weight
  omega

section EqualParts

variable [Fintype Ω] {level : Finset (Finset Ω)} {n w : ℕ}

theorem EqualParts.card_inside_mul_le (l : EqualParts level n w) (Z : Finset Ω) :
    #(inside level Z) * w ≤ #Z := by
  have hd : (inside level Z : Set (Finset Ω)).PairwiseDisjoint id := fun u hu v hv h =>
    l.disj u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 h
  calc
    _ = #((inside level Z).biUnion id) := by
      rw [card_biUnion hd]
      exact (sum_const_nat fun u hu => l.width u (mem_filter.mp hu).1).symm
    _ ≤ #Z := card_le_card (biUnion_subset.mpr fun u hu => (mem_filter.mp hu).2)

theorem EqualParts.weight_le (l : EqualParts level n w) (Z : Finset Ω) :
    weight level w Z ≤ 2 * #Z := by
  have := l.card_inside_mul_le Z
  unfold weight
  omega

/-- If the positions are divided into `n` blocks of size `w`, then there are `n * w` positions. -/
theorem EqualParts.size (l : EqualParts (Ω := Ω) level n w) : Fintype.card Ω = n * w := by
  have hd : (level : Set (Finset Ω)).PairwiseDisjoint id := fun u hu v hv h => l.disj u hu v hv h
  rw [← card_univ, ← l.cover, card_biUnion hd, ← l.count]
  exact sum_const_nat l.width

/-- Every set `Y` of positions is contained in a closed set `Z` such that the entropy on `Z` is at
most `2 * η * |Ω|` if the letters on `Y` are given. To see this, we choose a set `Z ⊇ Y` for which
`η` times the weight of `Z` minus the entropy on `Z` is as large as possible. -/
theorem exists_closed (f : Rank Ω) (l : EqualParts level n w) (η : ℝ) (hη : 0 ≤ η) (Y : Finset Ω) :
    ∃ Z, Y ⊆ Z ∧ Closed f level η Z ∧ f.cond Z Y ≤ 2 * η * Fintype.card Ω := by
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image (univ.filter (Y ⊆ ·))
    (fun Z => η * weight level w Z - f Z) ⟨Y, by simp⟩
  have hYZ : Y ⊆ Z := (mem_filter.mp hZ).2
  have key {U : Finset Ω} {j : ℕ} (h : weight level w Z + j ≤ weight level w (Z ∪ U)) :
      η * j ≤ f.cond U Z := by
    have h₁ := hmax (Z ∪ U) (mem_filter.mpr ⟨mem_univ _, hYZ.trans subset_union_left⟩)
    have h₂ : (weight level w Z : ℝ) + j ≤ weight level w (Z ∪ U) := by exact_mod_cast h
    have h₃ := mul_le_mul_of_nonneg_left h₂ hη
    unfold Rank.cond
    linarith
  refine ⟨Z, hYZ, ⟨fun U hU => key (weight_add_card_le level w hU), fun u hu h => ?_⟩, ?_⟩
  · rw [l.width u hu]
    exact (key (weight_add_width_le w hu h)).trans (f.cond_le_card_sdiff u Z)
  · have h₁ := hmax Y (by simp)
    have h₂ : (weight level w Z : ℝ) ≤ 2 * Fintype.card Ω := by
      exact_mod_cast (l.weight_le Z).trans (Nat.mul_le_mul_left 2 (card_le_univ Z))
    have h₃ := mul_le_mul_of_nonneg_left h₂ hη
    have h₄ : 0 ≤ η * weight level w Y := by positivity
    rw [f.cond_of_subset hYZ]
    linarith

end EqualParts

/-! ### Fixing the letters in few positions -/

/-- All words in `W₀ ⊆ W` have the same letters on `F`, and they are spread out on the other
positions: if `U` is disjoint from `F`, then every restriction to `U` occurs only in a small
fraction of the words in `W₀`. Here `rows` is the set of the rows, `B` is the number of positions in
a row, and `a` determines how small the fractions are and how large `F` may be. -/
structure SpreadWords (W W₀ : Finset (Ω → α)) (rows : Family Ω) (F : Finset Ω) (a B : ℕ) :
    Prop where
  nonempty : W₀.Nonempty
  subset : W₀ ⊆ W
  /-- The words in `W₀` agree on `F`. -/
  fixed : ∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ F, x i = y i
  /-- At least a fraction `|α| ^ (-B)` of the words in `W` is left. -/
  retained : #W ≤ #W₀ * Fintype.card α ^ B
  /-- The letters are fixed in at most `3 * a * B` positions. -/
  fixed_card : #F ≤ 3 * a * B
  /-- Every row that is not contained in `F` has at least `B / (100 * a)` positions outside `F`. -/
  gap : ∀ u ∈ rows, ¬ u ⊆ F → B ≤ 100 * a * #(u \ F)
  /-- If `U` is disjoint from `F`, then every restriction to `U` occurs in at most a fraction
  `|α| ^ (-|U| / (100 * a))` of the words in `W₀`. -/
  marginal : ∀ U : Finset Ω, Disjoint U F → ∀ x ∈ W₀,
    #(fiber W₀ U x) ^ (100 * a) * Fintype.card α ^ #U ≤ #W₀ ^ (100 * a)

variable {W₀ X : Finset (Ω → α)} {rows : Family Ω} {F U : Finset Ω} {a d B : ℕ}

/-- Some restriction to `U` occurs at least as often as on average. -/
theorem exists_frequent (hW : W.Nonempty) (U : Finset Ω) :
    ∃ y ∈ W, #W ≤ Fintype.card α ^ #U * #(fiber W U y) := by
  obtain ⟨y, hy, hmax⟩ := exists_max_image W (fun x => #(fiber W U x)) hW
  refine ⟨y, hy, (card_le_mul_card_image (f := restrictTo U) W _
    (forall_mem_image.mpr hmax)).trans ?_⟩
  rw [mul_comm]
  gcongr
  simpa using card_le_univ (W.image (restrictTo U))

/-- There are at most `|α| ^ (|Ω| - |F|)` words with given letters on `F`. -/
theorem card_fiber_le [Fintype Ω] (W : Finset (Ω → α)) (F : Finset Ω) (x : Ω → α) :
    #(fiber W F x) ≤ Fintype.card α ^ (Fintype.card Ω - #F) := by
  have hinj : Set.InjOn (restrictTo Fᶜ) (fiber W F x : Set (Ω → α)) := by
    intro y hy z hz he
    have hF := (mem_fiber.mp hy).2.trans (mem_fiber.mp hz).2.symm
    funext i
    by_cases hi : i ∈ F
    · exact restrictTo_eq.mp hF i hi
    · exact restrictTo_eq.mp he i (mem_compl.mpr hi)
  rw [← card_image_of_injOn hinj]
  simpa using card_le_univ ((fiber W F x).image (restrictTo Fᶜ))

/-- The calculation in the proof of `exists_spreadWords`. There `N` is the size of the alphabet, `D`
is the number of positions, `i` is the number of positions in which the letters are fixed, and `w`
and `w₀` are the numbers of words before and after fixing them. -/
theorem loss_bounds {N w w₀ D i : ℕ} (ha : 0 < a) (hN : 1 < N) (hi : i ≤ D)
    (hw : N ^ (D - 2 * a * B) ≤ w) (hw₀ : w₀ ≤ N ^ (D - i))
    (hloss : w ^ (100 * a) ≤ w₀ ^ (100 * a) * N ^ (2 * i)) :
    i ≤ 3 * a * B ∧ w ≤ w₀ * N ^ B := by
  have h : N ^ ((D - 2 * a * B) * (100 * a)) ≤ N ^ ((D - i) * (100 * a) + 2 * i) := by
    rw [Nat.pow_add, Nat.pow_mul N (D - 2 * a * B), Nat.pow_mul N (D - i)]
    exact ((Nat.pow_le_pow_left hw _).trans hloss).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw₀ _))
  have hsize : i ≤ 3 * a * B := by
    have he := (Nat.pow_le_pow_iff_right hN).mp h
    rw [Nat.mul_assoc 2] at he
    rw [Nat.mul_assoc 3]
    by_contra! hlt
    rw [show D - 2 * (a * B) = (D - i) + (i - 2 * (a * B)) by omega, Nat.add_mul] at he
    have := Nat.mul_le_mul_left (i - 2 * (a * B)) (show 100 ≤ 100 * a by omega)
    omega
  refine ⟨hsize, (Nat.pow_le_pow_iff_left (show 100 * a ≠ 0 by omega)).mp (hloss.trans ?_)⟩
  rw [Nat.mul_pow, ← Nat.pow_mul]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
  rw [Nat.mul_comm B, Nat.mul_assoc]
  rw [Nat.mul_assoc] at hsize
  omega

/-- Let `W` be a set of at least `|α| ^ (|Ω| - 2 * a * B)` words. We can fix the letters in a few
positions such that the remaining words of `W` are spread out on the other positions.

To see this, we choose a set `F` and letters on `F` for which `n ^ (100 * a) * |α| ^ w` is as large
as possible, where `n` is the number of words in `W` with these letters on `F`, and `w` is the
weight of `F`. -/
theorem exists_spreadWords [Fintype Ω] (l : EqualParts rows d B) (ha : 0 < a)
    (hN : 1 < Fintype.card α)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * a * B) ≤ #W) :
    ∃ W₀ F, SpreadWords W W₀ rows F a B := by
  have hn : 0 < Fintype.card α := Nat.zero_lt_of_lt hN
  have hW : W.Nonempty := card_pos.mp ((Nat.pow_pos hn).trans_le hsize)
  obtain ⟨⟨F, x⟩, hF, hmax⟩ := exists_max_image (univ ×ˢ W)
    (fun z => #(fiber W z.1 z.2) ^ (100 * a) * Fintype.card α ^ weight rows B z.1)
    (univ_nonempty.product hW)
  have hx : x ∈ W := (mem_product.mp hF).2
  have hsub : fiber W F x ⊆ W := filter_subset _ _
  have key {U : Finset Ω} {j : ℕ} {y : Ω → α} (hy : y ∈ fiber W F x)
      (h : weight rows B F + j ≤ weight rows B (F ∪ U)) :
      #(fiber (fiber W F x) U y) ^ (100 * a) * Fintype.card α ^ j ≤ #(fiber W F x) ^ (100 * a) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hn (n := weight rows B F))
    rw [fiber_fiber hy, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm j]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h)).trans
      (hmax (F ∪ U, y) (mem_product.mpr ⟨mem_univ _, hsub hy⟩))
  obtain ⟨hcard, hret⟩ := loss_bounds ha hN (card_le_univ F) hsize (card_fiber_le W F x) (by
    have h := hmax (∅, x) (mem_product.mpr ⟨mem_univ _, hx⟩)
    simp only [fiber_empty] at h
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)).trans (h.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (l.weight_le F)))))
  refine ⟨fiber W F x, F, ⟨x, self_mem_fiber hx F⟩, hsub, ?_, hret, hcard, ?_, ?_⟩
  · intro y hy z hz
    exact restrictTo_eq.mp ((mem_fiber.mp hy).2.trans (mem_fiber.mp hz).2.symm)
  · intro u hu huF
    obtain ⟨y, hy, hfreq⟩ := exists_frequent ⟨x, self_mem_fiber hx F⟩ (u \ F)
    have h := key (U := u \ F) hy (by
      rw [union_sdiff_self_eq_union]
      exact weight_add_width_le B hu huF)
    refine (Nat.pow_le_pow_iff_right hN).mp (Nat.le_of_mul_le_mul_left (h.trans ?_)
      (Nat.pow_pos (n := 100 * a) (card_pos.mpr ⟨y, self_mem_fiber hy (u \ F)⟩)))
    exact (Nat.pow_le_pow_left hfreq _).trans_eq (by ring)
  · exact fun U hU y hy => key hy (weight_add_card_le rows B hU)

/-! ### The entropy of the remaining words

Let `X` be a subset of `W₀` that contains at least `|W₀| / |α|` words.
-/

namespace SpreadWords

/-- At most `3 * a` rows are contained in `F`. -/
theorem card_inside_le [Fintype Ω] (h : SpreadWords W W₀ rows F a B) (l : EqualParts rows d B) :
    #(inside rows F) ≤ 3 * a :=
  Nat.le_of_mul_le_mul_right ((l.card_inside_mul_le F).trans h.fixed_card) l.pos

/-- The words agree on `F`, so the entropy on `F` is zero. -/
theorem entropy_fixed (h : SpreadWords W W₀ rows F a B) (hN : 1 < Fintype.card α)
    (hX : X.Nonempty) (hsub : X ⊆ W₀) : entropyRank X hX hN F = 0 := by
  have h₁ := entropyRank_cond_le (S := ∅) (T := F) hX hN one_pos fun x _ => by
    rw [fiber_empty]
    exact card_le_one.mpr (forall_mem_image.mpr fun y hy => forall_mem_image.mpr fun z hz =>
      restrictTo_eq.mpr (h.fixed y (hsub hy) z (hsub hz)))
  rw [Rank.cond, empty_union, Rank.empty, sub_zero, Nat.cast_one, logb_one] at h₁
  exact le_antisymm h₁ (Rank.nonneg _ F)

/-- On a set `U` disjoint from `F` the entropy of `X` is at least `|U| / (100 * a) - 1`. -/
theorem le_entropy (h : SpreadWords W W₀ rows F a B) (ha : 0 < a) (hN : 1 < Fintype.card α)
    (hX : X.Nonempty) (hsub : X ⊆ W₀) (hloss : #W₀ ≤ Fintype.card α * #X) (hU : Disjoint U F) :
    1 / (100 * (a : ℝ)) * #U - 1 ≤ entropyRank X hX hN U := by
  refine le_entropyRank hX hN fun x hx => ?_
  have hb : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.mpr hN
  have hb0 : (0 : ℝ) < Fintype.card α := by linarith
  have hx0 := card_fiber_pos hx U
  have hX0 : (0 : ℝ) < #X := Nat.cast_pos.mpr (card_pos.mpr hX)
  have ha0 : (0 : ℝ) < 100 * a := by positivity
  have h₁ : (#(fiber X U x) : ℝ) ^ (100 * a) * (Fintype.card α : ℝ) ^ #U ≤
      ((Fintype.card α : ℝ) * #X) ^ (100 * a) := by
    exact_mod_cast ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (card_le_card (filter_subset_filter _ hsub)) _)).trans (h.marginal U hU x (hsub hx))).trans
        (Nat.pow_le_pow_left hloss _)
  have h₂ := logb_le_logb_of_le hb (by positivity) h₁
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow,
    logb_mul hb0.ne' hX0.ne', logb_self_eq_one hb, mul_one] at h₂
  push_cast at h₂
  have h₃ : 1 / (100 * (a : ℝ)) * #U ≤
      1 + logb (Fintype.card α) #X - logb (Fintype.card α) #(fiber X U x) := by
    rw [one_div, inv_mul_le_iff₀ ha0]
    linarith
  linarith

/-- On the set of all positions the entropy of `X` is at least `|Ω| - (2 * a + 2) * B`. -/
theorem card_sub_entropy_le [Fintype Ω] (h : SpreadWords W W₀ rows F a B) (hB : 0 < B)
    (hN : 1 < Fintype.card α) (hX : X.Nonempty)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * a * B) ≤ #W)
    (hloss : #W₀ ≤ Fintype.card α * #X) :
    Fintype.card Ω - entropyRank X hX hN univ ≤ (2 * (a : ℝ) + 2) * B := by
  have hb : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.mpr hN
  have hb0 : (0 : ℝ) < Fintype.card α := by linarith
  have hX0 : (0 : ℝ) < #X := Nat.cast_pos.mpr (card_pos.mpr hX)
  have h₁ : (Fintype.card α : ℝ) ^ (Fintype.card Ω - 2 * a * B) ≤
      (Fintype.card α : ℝ) ^ (B + 1) * #X := by
    exact_mod_cast (hsize.trans h.retained).trans ((Nat.mul_le_mul_right _ hloss).trans_eq
      (by ring))
  have h₂ := logb_le_logb_of_le hb (by positivity) h₁
  rw [logb_mul (by positivity) hX0.ne', logb_pow, logb_pow, logb_self_eq_one hb, mul_one,
    mul_one] at h₂
  have h₃ : (Fintype.card Ω : ℝ) ≤ (Fintype.card Ω - 2 * a * B : ℕ) + 2 * a * B := by
    exact_mod_cast le_tsub_add
  have h₄ : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB
  rw [entropyRank_univ]
  push_cast at h₂
  linarith

end SpreadWords

end SixCycle
