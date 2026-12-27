module

public import Mathlib.Data.Finset.Prod
public import SixCycle.Blocks
public import SixCycle.Entropy
public import SixCycle.Graph
public import SixCycle.Lists
import ErdosHajnal.Assignment
import Mathlib.Data.Fintype.BigOperators

/-!
# Hits

Let `W` be a set of words, and let `(P, L)` be a pair consisting of a set of rows and a family of
blocks. We divide `W` into groups: the group of `x` consists of the words that agree with `x` on
`cover L` and have the same values `f_{R,i}` as `x` for all `R ⊂ P`. Suppose that on every group the
vector of the values `f_{P,j}(x)`, `j ∈ indices P \ L`, takes only few values (`FewValues`). Then in
each of these vectors some entry can be guessed from the other entries. More precisely, there are
lists of at most `k` values, where the list for `f_{P,j}(x)` does not depend on `f_{P,j}(x)` itself,
such that for every `x ∈ W` some `f_{P,j}(x)` lies in its list (`FewValues.hitLists`). We call this
a hit at `j`.

On a large part of `W` all words have a hit at the same set `j = target P L`, for all pairs `(P, L)`
under consideration (`HitLists.exists_fixedHit`). If the maps have the property `ShortLists` and if
`j` is the same for many sets `P` of the same size, then only few restrictions to `j` are possible
as soon as the letters in the corresponding sets `cover L` are fixed (`HitBound`). This is the main
result `exists_hits`. The theorem `HitBound.card_rowSets_le` applies it to closed sets `Z`: if the
letters in `Z` are given, then every set `j` that is not contained in `Z` still has many possible
restrictions. So `j` can be the common set only for few sets `P`.
-/

@[expose] public section

open Finset

namespace SixCycle

variable {Ω α Q : Type} [DecidableEq Ω] {f : Maps Ω α Q} {indices : Family Ω → Family Ω}
  {W : Finset (Ω → α)} {P L : Family Ω} {B M k sMax : ℕ}

open scoped Classical in
/-- The group of `x`: the words in `W` that agree with `x` on `cover L` and have the same values
`f_{R,i}` for all `R ⊂ P` and `i ∈ indices R`. -/
noncomputable def group (f : Maps Ω α Q) (indices : Family Ω → Family Ω) (W : Finset (Ω → α))
    (P L : Family Ω) (x : Ω → α) : Finset (Ω → α) :=
  W.filter fun y => (∀ i ∈ cover L, x i = y i) ∧ ∀ R ⊂ P, ∀ i ∈ indices R, f R i x = f R i y

theorem mem_group {x y : Ω → α} : y ∈ group f indices W P L x ↔ y ∈ W ∧
    (∀ i ∈ cover L, x i = y i) ∧ ∀ R ⊂ P, ∀ i ∈ indices R, f R i x = f R i y := by
  classical
  exact mem_filter

theorem group_self {x : Ω → α} (hx : x ∈ W) : x ∈ group f indices W P L x :=
  mem_group.mpr ⟨hx, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem group_eq {x y : Ω → α} (hL : ∀ i ∈ cover L, x i = y i)
    (hP : ∀ R ⊂ P, ∀ i ∈ indices R, f R i x = f R i y) :
    group f indices W P L x = group f indices W P L y := by
  classical
  refine filter_congr fun z _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨fun i hi => (hL i hi).symm.trans (h.1 i hi),
      fun R hR i hi => (hP R hR i hi).symm.trans (h.2 R hR i hi)⟩
  · exact ⟨fun i hi => (hL i hi).trans (h.1 i hi),
      fun R hR i hi => (hP R hR i hi).trans (h.2 R hR i hi)⟩

/-- The vector of the values `f_{P,j}(x)` with `j ∈ indices P` and `j ∉ L`. -/
def groupValues (f : Maps Ω α Q) (indices : Family Ω → Family Ω) (P L : Family Ω) (x : Ω → α) :
    ↥(indices P \ L) → Q :=
  fun j => f P j.val x

/-- On the group of every `x ∈ W` the vector `groupValues` takes fewer than `k ^ n` values, where
`n` is the number of its entries. -/
def FewValues [DecidableEq Q] (f : Maps Ω α Q) (indices : Family Ω → Family Ω) (k : ℕ)
    (W : Finset (Ω → α)) (P L : Family Ω) : Prop :=
  ∀ x ∈ W,
    ((group f indices W P L x).image (groupValues f indices P L)).card < k ^ (indices P \ L).card

/-- For every `j` and every word `x ∈ W` there is a list `S j x` of at most `k` values which only
depends on the letters of `x` in `cover L` and on the values in `SameEntries`, so not on
`f_{P,j}(x)`. Every word in `W` has a hit at some `j ∈ indices P \ L`, that is, `f_{P,j}(x)` is in
the list `S j x`. -/
def HitLists (f : Maps Ω α Q) (indices : Family Ω → Family Ω) (k : ℕ) (W : Finset (Ω → α))
    (P L : Family Ω) : Prop :=
  ∃ S : Finset Ω → (Ω → α) → Finset Q,
    (∀ j, ∀ x ∈ W, (S j x).card ≤ k) ∧
    (∀ j, ∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ cover L, x i = y i) →
      SameEntries indices f P j x y → S j x = S j y) ∧
    ∀ x ∈ W, ∃ j ∈ indices P \ L, f P j x ∈ S j x

/-- There are lists as in `HitLists` such that all words in `W` have a hit at the same `j`. -/
def FixedHit (f : Maps Ω α Q) (indices : Family Ω → Family Ω) (k : ℕ) (W : Finset (Ω → α))
    (P L : Family Ω) (j : Finset Ω) : Prop :=
  j ∈ indices P \ L ∧ ∃ S : (Ω → α) → Finset Q,
    (∀ x ∈ W, (S x).card ≤ k) ∧
    (∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ cover L, x i = y i) →
      SameEntries indices f P j x y → S x = S y) ∧
    ∀ x ∈ W, f P j x ∈ S x

/-- The consequence of the hits that will be used. For every pair `(P, L) ∈ A` let `target P L` be
the set at which the words have their hit. Suppose that for at least `M` sets `P` of the same size
`s ≤ sMax` there is a pair `(P, L) ∈ A` with `cover L ⊆ Z` and `target P L = j`. Then, if the
letters in `Z` are given, the words in `W` have fewer than `B` different restrictions to `j`. -/
def HitBound [DecidableEq α] (B M sMax : ℕ) (W : Finset (Ω → α))
    (A : Finset (Family Ω × Family Ω)) (target : Family Ω → Family Ω → Finset Ω) : Prop :=
  ∀ (s : ℕ), s ≤ sMax → ∀ (Z j : Finset Ω) (t : Finset (Family Ω)), M ≤ t.card →
    (∀ P ∈ t, P.card = s ∧ ∃ L, (P, L) ∈ A ∧ cover L ⊆ Z ∧ target P L = j) →
      ∀ x ∈ W, ((fiber W Z x).image (restrictTo j)).card < B

/-! ### Guessing one entry of a vector -/

/-- Let `S` be a set of fewer than `k ^ |ι|` vectors `z : ι → Q`. Then there are lists `T i z` of at
most `k` elements which do not depend on the entry `z i`, such that every `z ∈ S` satisfies
`z i ∈ T i z` for some `i`. -/
theorem exists_lists {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q] {S : Finset (ι → Q)}
    (hS : S.card < k ^ Fintype.card ι) :
    ∃ T : ι → (ι → Q) → Finset Q, (∀ i z, (T i z).card ≤ k) ∧
      (∀ i z z', (∀ j, j ≠ i → z j = z' j) → T i z = T i z') ∧ ∀ z ∈ S, ∃ i, z i ∈ T i z := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => ∅, fun _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, by simp⟩
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Fintype.card_eq_zero, pow_zero] at hS
    exact absurd (card_pos.2 hne) (by omega)
  -- for every nonempty subset of `S` some line contains at least one and at most `k` of its vectors
  obtain ⟨σ, hσ⟩ := ErdosHajnal.exists_assignment (k := k) S fun E hE hE' => by
    by_contra! h
    exact absurd (ErdosHajnal.pow_le_of_lines E hE' fun u hu j => (h j u hu).le)
      (not_le.2 ((card_le_card hE).trans_lt hS))
  refine ⟨fun i z => (ErdosHajnal.line (S.filter fun u => σ u = i) i z).image fun u => u i,
    fun i z => card_image_le.trans (hσ i z), fun i z z' h => ?_, fun z hz => ⟨σ z, ?_⟩⟩
  · refine congrArg _ (filter_congr fun u _ => forall₂_congr fun j hj => ?_)
    rw [h j hj]
  · exact mem_image.2 ⟨z, mem_filter.2 ⟨mem_filter.2 ⟨hz, rfl⟩, fun _ _ => rfl⟩, rfl⟩

/-- If the vector `groupValues` takes few values on every group, then there are lists of at most `k`
values such that every word in `W` has a hit. -/
theorem FewValues.hitLists [DecidableEq Q] (h : FewValues f indices k W P L) :
    HitLists f indices k W P L := by
  -- the lists for a word are determined by the set of vectors on its group
  let S (x : Ω → α) := (group f indices W P L x).image (groupValues f indices P L)
  have hS : ∀ x ∈ W, (S x).card < k ^ Fintype.card ↥(indices P \ L) := by
    intro x hx
    rw [Fintype.card_coe]
    exact h x hx
  choose! T h₁ h₂ h₃ using fun (S : Finset (↥(indices P \ L) → Q)) => exists_lists (k := k) (S := S)
  refine ⟨fun j x => if hj : j ∈ indices P \ L then T (S x) ⟨j, hj⟩ (groupValues f indices P L x)
    else ∅, fun j x hx => ?_, fun j x hx y _ hL he => ?_, fun x hx => ?_⟩ <;> beta_reduce
  · split
    · exact h₁ _ (hS x hx) _ _
    · exact Nat.zero_le _
  · split
    · rw [show S y = S x by unfold S; rw [group_eq hL he.1]]
      exact h₂ _ (hS x hx) _ _ _ fun i hi =>
        he.2 i.1 (mem_sdiff.mp i.2).1 fun e => hi (Subtype.ext e)
    · rfl
  · obtain ⟨j, hj⟩ := h₃ (S x) (hS x hx) _ (mem_image_of_mem _ (group_self hx))
    refine ⟨j.1, j.2, ?_⟩
    rw [dite_eq_left j.2]
    exact hj

/-! ### Hits at a common set -/

/-- If `g` maps the nonempty set `V` to `t`, then some fibre of `g` has at least `|V| / |t|`
elements of `V`. -/
theorem exists_large_fiber {X Y : Type} [DecidableEq Y] {V : Finset X} {t : Finset Y} {g : X → Y}
    (hg : ∀ x ∈ V, g x ∈ t) (hV : V.Nonempty) :
    ∃ x ∈ V, V.card ≤ t.card * (V.filter fun y => g y = g x).card := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image V (fun x => (V.filter fun y => g y = g x).card) hV
  refine ⟨x, hx, ?_⟩
  rw [Nat.mul_comm]
  refine card_le_mul_card_image_of_maps_to hg _ fun b _ => ?_
  rcases (V.filter fun y => g y = b).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]
    exact Nat.zero_le _
  · obtain ⟨hzV, rfl⟩ := mem_filter.mp hz
    exact hmax z hzV

/-- Suppose that there are lists as in `HitLists` for all pairs `(P, L) ∈ A`, and that
`indices P \ L` has at most `U` elements for these pairs. Then there is a set `W' ⊆ W` with
`|W'| ≥ |W| / U ^ |A|` such that for every pair in `A` all words in `W'` have a hit at the same set
`target P L`. -/
theorem HitLists.exists_fixedHit {U : ℕ} (A : Finset (Family Ω × Family Ω)) (hW : W.Nonempty)
    (hU : ∀ P L, (P, L) ∈ A → (indices P \ L).card ≤ U)
    (h : ∀ P L, (P, L) ∈ A → HitLists f indices k W P L) :
    ∃ W' ⊆ W, W'.Nonempty ∧ W.card ≤ U ^ A.card * W'.card ∧
      ∃ target : Family Ω → Family Ω → Finset Ω,
        ∀ P L, (P, L) ∈ A → FixedHit f indices k W' P L (target P L) := by
  classical
  unfold HitLists at h
  choose! S hlen hread j hj hhit using h
  have hg : ∀ x ∈ W, (fun a : ↥A => j a.1.1 a.1.2 x) ∈
      Fintype.piFinset fun a : ↥A => indices a.1.1 \ a.1.2 :=
    fun x hx => Fintype.mem_piFinset.mpr fun a => hj _ _ a.2 x hx
  obtain ⟨z, hz, hcard⟩ := exists_large_fiber hg hW
  refine ⟨W.filter fun x => (fun a : ↥A => j a.1.1 a.1.2 x) = fun a => j a.1.1 a.1.2 z,
    filter_subset _ _, ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩, hcard.trans (Nat.mul_le_mul_right _ ?_),
    fun P L => j P L z, fun P L ha => ⟨hj P L ha z hz, S P L (j P L z), ?_, ?_, ?_⟩⟩
  · rw [Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ U fun a _ => hU _ _ a.2).trans_eq ?_
    rw [card_univ, Fintype.card_coe]
  · exact fun x hx => hlen P L ha _ x (mem_filter.mp hx).1
  · exact fun x hx y hy => hread P L ha _ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have he : j P L x = j P L z := congrFun he ⟨(P, L), ha⟩
    change f P (j P L z) x ∈ S P L (j P L z) x
    rw [← he]
    exact hhit P L ha x hx

/-- Suppose that for at least `M` sets `P` of the same size `s ≤ sMax` there is some `L` with
`cover L ⊆ Z` such that all words in `W` have a hit at the same set `j`. Then the words in `W` that
agree with `x` on `Z` have fewer than `B` different restrictions to `j`. -/
theorem ShortLists.fixedHit_bound [DecidableEq α] (hf : ShortLists B M k sMax indices f) {s : ℕ}
    (hs : s ≤ sMax) (Z j : Finset Ω) (t : Finset (Family Ω)) (ht : M ≤ t.card)
    (h : ∀ P ∈ t, P.card = s ∧ ∃ L, cover L ⊆ Z ∧ FixedHit f indices k W P L j) (x : Ω → α) :
    ((fiber W Z x).image (restrictTo j)).card < B := by
  unfold FixedHit at h
  choose! hcard L hL _ S hlen hread hhit using h
  refine hf.image_card_lt hs j _ t ht hcard S (fun P hP y hy => hlen P hP y (mem_fiber.mp hy).1)
    (fun P hP y hy z hz => ?_) fun P hP y hy => hhit P hP y (mem_fiber.mp hy).1
  obtain ⟨hyW, hy⟩ := mem_fiber.mp hy
  obtain ⟨hzW, hz⟩ := mem_fiber.mp hz
  exact hread P hP y hyW z hzW
    (restrictTo_eq.mp (restrictTo_mono (hL P hP) (hy.trans hz.symm)))

/-- **Hits at common sets.** Let the maps have the property `ShortLists`, and suppose that for every
pair `(P, L) ∈ A` the vector `groupValues` takes few values on every group and has at most `U`
entries. Then there is a set `W' ⊆ W` with `|W'| ≥ |W| / U ^ |A|`, and for every pair in `A` a set
`target P L ∈ indices P \ L`, such that `HitBound` holds. -/
theorem exists_hits [DecidableEq α] [DecidableEq Q] {U : ℕ} (hf : ShortLists B M k sMax indices f)
    (A : Finset (Family Ω × Family Ω)) (hW : W.Nonempty)
    (hU : ∀ P L, (P, L) ∈ A → (indices P \ L).card ≤ U)
    (hfew : ∀ P L, (P, L) ∈ A → FewValues f indices k W P L) :
    ∃ W' ⊆ W, W'.Nonempty ∧ W.card ≤ U ^ A.card * W'.card ∧
      ∃ target : Family Ω → Family Ω → Finset Ω,
        (∀ P L, (P, L) ∈ A → target P L ∈ indices P \ L) ∧ HitBound B M sMax W' A target := by
  obtain ⟨W', hsub, hne, hcard, target, h⟩ :=
    HitLists.exists_fixedHit A hW hU fun P L ha => (hfew P L ha).hitLists
  refine ⟨W', hsub, hne, hcard, target, fun P L ha => (h P L ha).1, ?_⟩
  intro s hs Z j t ht hj x _
  refine hf.fixedHit_bound hs Z j t ht (fun P hP => ?_) x
  obtain ⟨hs, L, ha, hZ, rfl⟩ := hj P hP
  exact ⟨hs, L, hZ, h P L ha⟩

/-! ### Entropy -/

namespace HitBound

/-- Let `Z` be closed for the entropy of the words in `W`, let `j` be a set that is not contained in
`Z`, and let `log B < η`, with logarithms to base `|α|`. Then fewer than `M` sets `P` of the same
size `s ≤ sMax` occur in pairs `(P, L) ∈ A` with `cover L ⊆ Z` and `target P L = j`. For otherwise
the entropy of `j` given `Z` is at most `log B`, but it is at least `η` since `j` has a position
outside `Z`. -/
theorem card_lt [DecidableEq α] [Fintype α] {A : Finset (Family Ω × Family Ω)}
    {target : Family Ω → Family Ω → Finset Ω} (h : HitBound B M sMax W A target)
    (hne : W.Nonempty) (ha : 1 < Fintype.card α) (hB : 0 < B) {s : ℕ} (hs : s ≤ sMax)
    {Z j : Finset Ω} {level : Family Ω} {η : ℝ}
    (hZ : Closed (entropyRank W hne ha) level η Z) (hj : ¬ j ⊆ Z)
    (hlog : Real.logb (Fintype.card α) B < η) (t : Finset (Family Ω))
    (ht : ∀ P ∈ t, P.card = s ∧ ∃ L, (P, L) ∈ A ∧ cover L ⊆ Z ∧ target P L = j) :
    t.card < M := by
  by_contra! hM
  obtain ⟨u, hu, huZ⟩ := not_subset.mp hj
  have hlow := hZ.ent {u} (disjoint_singleton_left.mpr huZ)
  rw [card_singleton, Nat.cast_one, mul_one] at hlow
  have hup := entropyRank_cond_le hne ha hB fun x hx => (h s hs Z j t hM ht x hx).le
  exact ((hlow.trans ((entropyRank W hne ha).cond_mono (singleton_subset_iff.mpr hu) Z)).trans
    hup).not_gt hlog

/-- Let `log B < η`, let `family` be a collection of closed sets, and let `t` be a collection of
sets `P` of the same size `s ≤ sMax`. Suppose that for every `P ∈ t` there are a pair `(P, L) ∈ A`
with `target P L ∈ targets` and a set `Z ∈ family` that contains `cover L` but not `target P L`.
Then `t` has at most `|family| * |targets| * (M - 1)` elements, since every pair of `Z` and
`target P L` occurs for fewer than `M` sets `P`. -/
theorem card_rowSets_le {Ω α : Type} [DecidableEq Ω] [DecidableEq α] [Fintype α] {B M sMax : ℕ}
    {W : Finset (Ω → α)} {A : Finset (Family Ω × Family Ω)}
    {target : Family Ω → Family Ω → Finset Ω} (h : HitBound B M sMax W A target)
    (hne : W.Nonempty) (ha : 1 < Fintype.card α) (hB : 0 < B)
    {s : ℕ} (hs : s ≤ sMax) {level : Family Ω} {η : ℝ}
    (hlog : Real.logb (Fintype.card α) B < η)
    (family targets : Family Ω)
    (hg : ∀ Z ∈ family, Closed (entropyRank W hne ha) level η Z)
    (t : Finset (Family Ω))
    (hh : ∀ P ∈ t, P.card = s ∧ ∃ L, (P, L) ∈ A ∧ target P L ∈ targets ∧
      ∃ Z ∈ family, cover L ⊆ Z ∧ ¬ target P L ⊆ Z) :
    t.card ≤ family.card * targets.card * (M - 1) := by
  classical
  let U (a : Finset Ω × Finset Ω) := t.filter fun P =>
    ¬ a.2 ⊆ a.1 ∧ ∃ L, (P, L) ∈ A ∧ cover L ⊆ a.1 ∧ target P L = a.2
  have hsub : t ⊆ (family ×ˢ targets).biUnion U := by
    intro P hP
    obtain ⟨_, L, hL, hj, Z, hZ, hcov, hno⟩ := hh P hP
    exact mem_biUnion.mpr ⟨(Z, target P L), mem_product.mpr ⟨hZ, hj⟩,
      mem_filter.mpr ⟨hP, hno, L, hL, hcov, rfl⟩⟩
  have hsmall : ∀ a ∈ family ×ˢ targets, (U a).card ≤ M - 1 := by
    intro a ha'
    rcases (U a).eq_empty_or_nonempty with he | ⟨P, hP⟩
    · rw [he]
      exact Nat.zero_le _
    · exact Nat.le_sub_one_of_lt (h.card_lt hne ha hB hs (hg a.1 (mem_product.mp ha').1)
        (mem_filter.mp hP).2.1 hlog (U a) fun P' hP' =>
          ⟨(hh P' (mem_filter.mp hP').1).1, (mem_filter.mp hP').2.2⟩)
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hsmall).trans_eq
    (by rw [card_product]))

end HitBound

end SixCycle
