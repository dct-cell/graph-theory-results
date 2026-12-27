module

public import SixCycle.Entropy
public import SixCycle.Families
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first family of closed sets

Let `F` be the set of the positions in which the letters are fixed, and let `f` be the entropy of
the remaining words. We choose a set `C` of `k` rows that are not contained in `F`, and for every
row `i ∈ C` a closed set `Z i` that contains `F` and all rows in `C` except `i`, and only few other
positions. Then for every proper subset `J` of `C` the intersection of the sets `Z i` with
`i ∈ C \ J` contains exactly the rows in `J` and the rows that are contained in `F`. The structure
`FirstFamily` describes this property.

To find `C` we divide the rows that are not contained in `F` into groups of `k` rows, and read these
groups in two opposite orders. The entropy on the set of all positions is almost as large as
possible. So by the chain rule there is a group whose entropy is almost as large as possible in both
orders, even if all letters before the group are given. We take the rows in this group for `C`, and
the closed sets from `exists_closed`. They have only few other positions by `mul_card_sdiff_le`. The
main result is `SpreadWords.exists_firstFamily`.
-/

@[expose] public section

open Finset

namespace SixCycle

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
variable {f : Rank Ω} {rows C : Family Ω} {F : Finset Ω} {a k d B : ℕ}

/-- The family `first` consists of at most `d ^ 2` closed sets. For every set `J` of fewer than `k`
rows in `C` it has a nonempty subfamily whose intersection contains exactly the rows in `J` and the
rows that are contained in `F`, and at most `(|J| + 1) * B` positions outside `F`. -/
structure FirstFamily (f : Rank Ω) (rows : Family Ω) (F : Finset Ω) (C first : Family Ω)
    (d k B : ℕ) : Prop where
  count : #first ≤ d ^ 2
  closed : ∀ Z ∈ first, Closed f rows (1 / (d : ℝ) ^ 2) Z
  realize : ∀ J ⊆ C, #J < k → ∃ S ⊆ first, S.Nonempty ∧
    inside rows (common S) = inside rows F ∪ J ∧ #(common S \ F) ≤ (#J + 1) * B

/-! ### Intersections of the closed sets -/

/-- Suppose that every row that is not contained in `F` has more than `B / k` positions outside `F`,
and that `Z` has at most `B / k` positions outside `F` and outside the rows in `C \ {i}`. Then every
row that is contained in `Z` is contained in `F` or belongs to `C \ {i}`. -/
theorem subset_or_mem_of_subset (l : EqualParts rows d B) (hC : C ⊆ rows \ inside rows F)
    (hgap : ∀ u ∈ rows, ¬ u ⊆ F → B ≤ 100 * a * #(u \ F)) (hak : 100 * a < k)
    {i Z u : Finset Ω} (hZ : k * #(Z \ (F ∪ (cover C \ i))) ≤ B) (hu : u ∈ rows) (huZ : u ⊆ Z) :
    u ⊆ F ∨ u ∈ C ∧ u ≠ i := by
  by_contra! h
  obtain ⟨huF, huC⟩ := h
  have hsub : u \ F ⊆ Z \ (F ∪ (cover C \ i)) := by
    intro x hx
    obtain ⟨hxu, hxF⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨huZ hxu, fun h => ?_⟩
    obtain ⟨hxC, hxi⟩ := mem_sdiff.mp ((mem_union.mp h).resolve_left hxF)
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hxC
    obtain rfl : u = v := by
      by_contra hne
      exact disjoint_left.mp (l.disj u hu v (mem_sdiff.mp (hC hv)).1 hne) hxu hxv
    exact hxi (huC hv ▸ hxu)
  have hpos : 0 < #(u \ F) := card_pos.mpr (sdiff_nonempty.mpr huF)
  exact ((Nat.mul_le_mul_left k (card_le_card hsub)).trans (hZ.trans (hgap u hu huF))).not_gt
    (Nat.mul_lt_mul_of_pos_right hak hpos)

/-- Let `C` be a set of `k` rows that are not contained in `F`. For every `i ∈ C` let `Z i` be a
closed set that contains `F` and all rows in `C` except `i`, and at most `B / k` other positions.
Then the sets `Z i` have the property in `FirstFamily`: for `J ⊆ C` we take the sets `Z i` with
`i ∈ C \ J`. -/
theorem FirstFamily.of_closed (l : EqualParts rows d B) (hC : C ⊆ rows \ inside rows F)
    (hCk : #C = k) (hgap : ∀ u ∈ rows, ¬ u ⊆ F → B ≤ 100 * a * #(u \ F)) (hak : 100 * a < k)
    {Z : Finset Ω → Finset Ω} (hsub : ∀ i ∈ C, F ∪ (cover C \ i) ⊆ Z i)
    (hclosed : ∀ i ∈ C, Closed f rows (1 / (d : ℝ) ^ 2) (Z i))
    (hZ : ∀ i ∈ C, k * #(Z i \ (F ∪ (cover C \ i))) ≤ B) :
    FirstFamily f rows F C (C.image Z) d k B := by
  have hrow {i : Finset Ω} (hi : i ∈ C) : i ∈ rows := (mem_sdiff.mp (hC hi)).1
  refine ⟨?_, forall_mem_image.mpr hclosed, fun J hJ hJk => ?_⟩
  · exact card_image_le.trans ((card_le_card fun i hi => hrow hi).trans
      (l.count.trans_le (Nat.le_self_pow two_ne_zero d)))
  have hne : (C \ J).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hJ]
    omega
  refine ⟨(C \ J).image Z, image_subset_image sdiff_subset, hne.image Z, ?_, ?_⟩
  · ext u
    simp only [inside, mem_union, mem_filter, subset_common, forall_mem_image]
    constructor
    · rintro ⟨hu, h⟩
      have hor {i : Finset Ω} (hi : i ∈ C \ J) := subset_or_mem_of_subset l hC hgap hak
        (hZ i (mem_sdiff.mp hi).1) hu (h hi)
      by_cases huF : u ⊆ F
      · exact Or.inl ⟨hu, huF⟩
      · obtain ⟨i, hi⟩ := hne
        by_contra! hn
        exact ((hor (mem_sdiff.mpr ⟨((hor hi).resolve_left huF).1, hn.2⟩)).resolve_left huF).2 rfl
    · rintro (⟨hu, huF⟩ | hu)
      · exact ⟨hu, fun i hi => huF.trans (subset_union_left.trans (hsub i (mem_sdiff.mp hi).1))⟩
      · refine ⟨hrow (hJ hu), fun i hi => ?_⟩
        obtain ⟨hiC, hiJ⟩ := mem_sdiff.mp hi
        exact (subset_sdiff.mpr ⟨subset_cover_of_mem (hJ hu), l.disj u (hrow (hJ hu)) i (hrow hiC)
          fun h => hiJ (h ▸ hu)⟩).trans (subset_union_right.trans (hsub i hiC))
  · -- outside `F` and the rows in `J` there are only the other positions of the sets `Z i`
    let E (i : Finset Ω) := Z i \ (F ∪ (cover C \ i))
    have hE : #(C.biUnion E) ≤ B := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.zero_lt_of_lt hJk)
      calc
        k * #(C.biUnion E) ≤ k * ∑ i ∈ C, #(E i) := Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _i ∈ C, B := by rw [mul_sum]; exact sum_le_sum hZ
        _ = k * B := by rw [sum_const, smul_eq_mul, hCk]
    have hcover : #(cover J) ≤ #J * B :=
      card_biUnion_le_card_mul J id B fun i hi => (l.width i (hrow (hJ hi))).le
    have h : common ((C \ J).image Z) \ F ⊆ cover J ∪ C.biUnion E := by
      intro x hx
      obtain ⟨hx, hxF⟩ := mem_sdiff.mp hx
      by_cases hxJ : x ∈ cover J
      · exact mem_union_left _ hxJ
      obtain ⟨i, hi, hxi⟩ : ∃ i ∈ C \ J, x ∉ cover C \ i := by
        by_cases hxC : x ∈ cover C
        · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxC
          exact ⟨i, mem_sdiff.mpr ⟨hi, fun h => hxJ (subset_cover_of_mem h hxi)⟩,
            fun h => (mem_sdiff.mp h).2 hxi⟩
        · obtain ⟨i, hi⟩ := hne
          exact ⟨i, hi, fun h => hxC (mem_sdiff.mp h).1⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, (mem_sdiff.mp hi).1, mem_sdiff.mpr
        ⟨mem_common.mp hx _ (mem_image_of_mem Z hi), fun h => hxi ((mem_union.mp h).resolve_left
          hxF)⟩⟩)
    rw [Nat.add_mul, Nat.one_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add hcover hE))

/-! ### Reading disjoint sets in two orders -/

/-- The difference between the number of positions in `A` and the entropy on `A` if the letters on
`L` are given, plus the same difference if the letters on `R` are given. We use this for sets `L`
and `R` that together contain all positions outside `A`. -/
def deficit (f : Rank Ω) (A L R : Finset Ω) : ℝ :=
  (#A - f.cond A L) + (#A - f.cond A R)

omit [Fintype Ω] in
theorem deficit_nonneg (f : Rank Ω) (A L R : Finset Ω) : 0 ≤ deficit f A L R :=
  add_nonneg (sub_nonneg.mpr (f.cond_le_card A L)) (sub_nonneg.mpr (f.cond_le_card A R))

omit [Fintype Ω] in
/-- The chain rule in two opposite orders: `A` is read before `U` in the first order, and after `U`
in the second order. -/
theorem deficit_union (f : Rank Ω) {A U : Finset Ω} (h : Disjoint A U) (L R : Finset Ω) :
    deficit f (A ∪ U) L R = deficit f A L (R ∪ U) + deficit f U (L ∪ A) R := by
  have h₁ := f.chain A U L
  have h₂ := f.chain U A R
  rw [union_comm U A] at h₂
  unfold deficit
  rw [h₁, h₂, card_union_of_disjoint h]
  push_cast
  ring

/-- Suppose that each of the disjoint sets `A i` has deficit at least `δ` for all `L` and `R` that
together contain the positions outside `A i`. Then the union of `n` of these sets has deficit at
least `n * δ` for all `L` and `R` that together contain the positions outside the union. -/
theorem card_mul_le_deficit {ι : Type*} [DecidableEq ι] (f : Rank Ω) {A : ι → Finset Ω}
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {δ : ℝ}
    (hδ : ∀ i L R, A i ∪ L ∪ R = univ → δ ≤ deficit f (A i) L R) (E : Finset ι) (L R : Finset Ω)
    (h : E.biUnion A ∪ L ∪ R = univ) : #E * δ ≤ deficit f (E.biUnion A) L R := by
  induction E using Finset.induction_on generalizing L R with
  | empty => simp [deficit, Rank.cond]
  | insert i E hi ih =>
    rw [biUnion_insert] at h ⊢
    have hd : Disjoint (A i) (E.biUnion A) := (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hA i j fun hij => hi (hij ▸ hj)
    rw [deficit_union f hd, card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (hδ i L _ (by rw [← h]; ac_rfl)) (ih _ _ (by rw [← h]; ac_rfl))

/-- Let `A₁, …, A_t` be disjoint sets. Then for some `i` there are sets `L` and `R` that together
contain all positions outside `A_i` such that the deficit of `A_i` is at most
`2 * (|Ω| - f Ω) / t`. -/
theorem exists_small_deficit (f : Rank Ω) {t : ℕ} (ht : 0 < t) {A : Fin t → Finset Ω}
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∃ i L R, A i ∪ L ∪ R = univ ∧ t * deficit f (A i) L R ≤ 2 * (Fintype.card Ω - f univ) := by
  obtain ⟨⟨i, L, R⟩, hs, hmin⟩ := exists_min_image
    ((univ : Finset (Fin t × Finset Ω × Finset Ω)).filter fun s => A s.1 ∪ s.2.1 ∪ s.2.2 = univ)
    (fun s => deficit f (A s.1) s.2.1 s.2.2) ⟨(⟨0, ht⟩, univ, univ), by simp⟩
  refine ⟨i, L, R, (mem_filter.mp hs).2, ?_⟩
  let U := univ.biUnion A
  have h₁ : t * deficit f (A i) L R ≤ deficit f U Uᶜ Uᶜ := by
    simpa using card_mul_le_deficit f hA (fun j L' R' h =>
      hmin (j, L', R') (mem_filter.mpr ⟨mem_univ _, h⟩)) univ Uᶜ Uᶜ (by simp [U])
  have h₂ : deficit f U Uᶜ Uᶜ = 2 * (#U + f Uᶜ - f univ) := by
    rw [deficit, Rank.cond, union_comm, union_compl]
    ring
  have h₃ : (#U : ℝ) + #Uᶜ = Fintype.card Ω := by exact_mod_cast card_add_card_compl U
  linarith [f.le_card Uᶜ]

/-- In a set of at least `t * k` elements there are `t` disjoint subsets of size `k`. -/
theorem exists_disjoint_subsets {β : Type*} [DecidableEq β] {s : Finset β} {t : ℕ}
    (h : t * k ≤ #s) : ∃ A : Fin t → Finset β, (∀ i, A i ⊆ s ∧ #(A i) = k) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t × Fin k) (β := s) (by simpa)
  refine ⟨fun i => univ.image fun j => (e (i, j)).1, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact image_subset_iff.mpr fun j _ => (e (i, j)).2
  · rw [card_image_of_injective _ fun j j' h =>
      (Prod.mk.inj (e.injective (Subtype.ext h))).2, card_univ, Fintype.card_fin]
  · refine disjoint_left.mpr fun x hi hj => hij ?_
    obtain ⟨u, -, hu⟩ := mem_image.mp hi
    obtain ⟨v, -, hv⟩ := mem_image.mp hj
    exact (Prod.mk.inj (e.injective (Subtype.ext (hu.trans hv.symm)))).1

/-! ### The choice of the rows -/

/-- Let `Z` be a set that contains `F` and a subset `T` of `A`. If the deficit of `A` is small, and
if the entropy on `Z` is small when the letters on `F ∪ T` are given, then `Z` has only few
positions outside `F ∪ T`. We assume that the letters on `F` are fixed and that the entropy on every
set disjoint from `F` is at least `ρ` times its size minus one. -/
theorem mul_card_sdiff_le {A T L R Z : Finset Ω} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hF : f F = 0)
    (hlow : ∀ U, Disjoint U F → ρ * #U - 1 ≤ f U) (hcover : A ∪ L ∪ R = univ) (hT : T ⊆ A)
    (hZ : F ∪ T ⊆ Z) :
    ρ * #(Z \ (F ∪ T)) ≤ 2 * f.cond Z (F ∪ T) + 2 + deficit f A L R := by
  let Y := Z \ (F ∪ A)
  have side (V : Finset Ω) : ρ * #(Y ∩ V) - 1 + f.cond A V ≤ f Z + #(A \ Z) := by
    have h₁ : Disjoint (Y ∩ V) F := sdiff_disjoint.mono inter_subset_left subset_union_left
    have h₂ : Y ∩ V ∪ A ⊆ Z ∪ A \ Z := by grind
    have h₃ := f.cond_anti (inter_subset_right : Y ∩ V ⊆ V) A
    change _ ≤ f (Y ∩ V ∪ A) - f (Y ∩ V) at h₃
    linarith [hlow _ h₁, (f.mono h₂).trans (f.subadd _ _), f.le_card (A \ Z)]
  -- a position in `Y` belongs to `L` or to `R`
  have hY : (#Y : ℝ) ≤ #(Y ∩ L) + #(Y ∩ R) := by
    have h : Y ⊆ Y ∩ L ∪ Y ∩ R := fun x hx => by
      have := hcover.ge (mem_univ x)
      grind
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  have h₁ : (#(Z \ (F ∪ T)) : ℝ) ≤ #Y + #((A ∩ Z) \ T) := by
    have h : Z \ (F ∪ T) ⊆ Y ∪ (A ∩ Z) \ T := by grind
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  have h₂ : (#((A ∩ Z) \ T) : ℝ) + #T = #(A ∩ Z) := by
    exact_mod_cast card_sdiff_add_card_eq_card (subset_inter hT (subset_union_right.trans hZ))
  have h₃ : (#(A \ Z) : ℝ) + #(A ∩ Z) = #A := by exact_mod_cast card_sdiff_add_card_inter A Z
  have h₄ := mul_le_mul_of_nonneg_left h₁ hρ
  have h₅ := mul_le_mul_of_nonneg_left hY hρ
  have h₆ := mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α := ℝ) #((A ∩ Z) \ T))
  have h₇ := Nat.cast_nonneg (α := ℝ) #((A ∩ Z) \ T)
  rw [f.cond_of_subset hZ, deficit]
  linarith [side L, side R, f.subadd F T, f.le_card T]

/-- The calculation in the proof of `exists_firstFamily_of_entropy`. -/
theorem mul_le_of_bounds {a k B g x δ : ℝ} (ha : 0 < a) (hk : 2000 * (a + 1) ^ 2 ≤ k)
    (hB : k ^ 2 ≤ B) (hx : k ^ 2 * x ≤ 2 * B) (hδ : k ^ 2 * δ ≤ 8 * (a + 1) * B)
    (hg : 1 / (100 * a) * g ≤ 2 * x + 2 + δ) : k * g ≤ B := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hB0 : 0 ≤ B := (sq_nonneg k).trans hB
  have h₁ : k ^ 2 * (1 / (100 * a) * g) ≤ 14 * (a + 1) * B := by
    have h₂ := mul_le_mul_of_nonneg_left hg (sq_nonneg k)
    have h₃ : 0 ≤ a * B := by positivity
    linarith
  refine le_of_mul_le_mul_left ?_ hk0
  calc
    k * (k * g) = 100 * a * (k ^ 2 * (1 / (100 * a) * g)) := by field_simp
    _ ≤ 100 * a * (14 * (a + 1) * B) := by gcongr
    _ = 1400 * a * (a + 1) * B := by ring
    _ ≤ k * B := by gcongr; nlinarith

/-- Suppose that at most `3 * a` rows are contained in `F` and that every other row has at least
`B / (100 * a)` positions outside `F`. Suppose further that the entropy `f` is zero on `F`, at least
`|U| / (100 * a) - 1` on every set `U` disjoint from `F`, and at least `|Ω| - (2 * a + 2) * B` on
the set of all positions. Then there are `k` rows that are not contained in `F` with a first family
of closed sets. -/
theorem exists_firstFamily_of_entropy (f : Rank Ω) (l : EqualParts rows d B) (hd : d = k ^ 3)
    (ha : 0 < a) (hk : 2000 * (a + 1) ^ 2 ≤ k) (hB : k ^ 2 ≤ B) (hin : #(inside rows F) ≤ 3 * a)
    (hgap : ∀ u ∈ rows, ¬ u ⊆ F → B ≤ 100 * a * #(u \ F)) (hF : f F = 0)
    (hlow : ∀ U, Disjoint U F → 1 / (100 * (a : ℝ)) * #U - 1 ≤ f U)
    (htotal : Fintype.card Ω - f univ ≤ (2 * (a : ℝ) + 2) * B) :
    ∃ C ⊆ rows \ inside rows F, #C = k ∧ ∃ first, FirstFamily f rows F C first d k B := by
  have hak : 100 * a < k := by nlinarith
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  -- there are `k ^ 2 - 1` disjoint groups of `k` rows, and one of them has a small deficit
  have hspace : (k ^ 2 - 1) * k ≤ #(rows \ inside rows F) := by
    rw [card_sdiff_of_subset (show inside rows F ⊆ rows from filter_subset _ _), l.count, hd,
      Nat.sub_mul, pow_succ k 2]
    omega
  obtain ⟨G, hG, hdisj⟩ := exists_disjoint_subsets hspace
  have hrow {i : Fin (k ^ 2 - 1)} {u : Finset Ω} (hu : u ∈ G i) : u ∈ rows :=
    (mem_sdiff.mp ((hG i).1 hu)).1
  obtain ⟨j, L, R, hcover, hdef⟩ := exists_small_deficit f (by omega) (A := fun j => cover (G j))
    fun i j hij => (disjoint_biUnion_left _ _ _).mpr fun u hu => (disjoint_biUnion_right _ _ _).mpr
      fun v hv => l.disj u (hrow hu) v (hrow hv) fun h =>
        disjoint_left.mp (hdisj i j hij) hu (h ▸ hv)
  obtain ⟨hC, hCk⟩ := hG j
  have hδ : (k : ℝ) ^ 2 * deficit f (cover (G j)) L R ≤ 8 * (a + 1) * B := by
    have h₁ : (k : ℝ) ^ 2 ≤ 2 * (k ^ 2 - 1 : ℕ) := by exact_mod_cast (by omega)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (deficit_nonneg f (cover (G j)) L R)
    linarith
  have hx : (k : ℝ) ^ 2 * (2 * (1 / (d : ℝ) ^ 2) * Fintype.card Ω) ≤ 2 * B := by
    have h₁ : (k : ℝ) ^ 2 ≤ d := by
      exact_mod_cast hd ▸ Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
    have h₂ : (0 : ℝ) < d := Nat.cast_pos.mpr (hd ▸ Nat.pow_pos (by omega))
    calc
      _ = (k : ℝ) ^ 2 / d * (2 * B) := by rw [l.size]; push_cast; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one h₂).mpr h₁)
  -- the closed sets for this group have only few other positions
  have key : ∀ i ∈ G j, ∃ Z, F ∪ (cover (G j) \ i) ⊆ Z ∧
      Closed f rows (1 / (d : ℝ) ^ 2) Z ∧ k * #(Z \ (F ∪ (cover (G j) \ i))) ≤ B := by
    intro i _
    obtain ⟨Z, hsub, hclosed, hcond⟩ := exists_closed f l (1 / (d : ℝ) ^ 2) (by positivity)
      (F ∪ (cover (G j) \ i))
    refine ⟨Z, hsub, hclosed, ?_⟩
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    have h := mul_card_sdiff_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hF
      hlow hcover sdiff_subset hsub
    exact_mod_cast mul_le_of_bounds (a := a) (k := k) (B := B) (by positivity)
      (by exact_mod_cast hk) (by exact_mod_cast hB)
      ((mul_le_mul_of_nonneg_left hcond (by positivity)).trans hx) hδ h
  choose! Z hsub hclosed hZ using key
  exact ⟨G j, hC, hCk, _, .of_closed l hC hCk hgap hak hsub hclosed hZ⟩

/-- Let `W₀` be a set of words that agree on `F` and are spread out on the other positions, and let
`X` be a subset of at least `|W₀| / |α|` words. Then there are `k` rows that are not contained in
`F` with a first family of closed sets for the entropy of `X`. -/
theorem SpreadWords.exists_firstFamily {α : Type} [Fintype α] [DecidableEq α]
    {W W₀ X : Finset (Ω → α)} (h : SpreadWords W W₀ rows F a B) (l : EqualParts rows d B)
    (hd : d = k ^ 3) (ha : 0 < a) (hk : 2000 * (a + 1) ^ 2 ≤ k) (hB : k ^ 2 ≤ B)
    (hN : 1 < Fintype.card α) (hX : X.Nonempty) (hsub : X ⊆ W₀)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * a * B) ≤ #W)
    (hloss : #W₀ ≤ Fintype.card α * #X) :
    ∃ C ⊆ rows \ inside rows F, #C = k ∧
      ∃ first, FirstFamily (entropyRank X hX hN) rows F C first d k B :=
  exists_firstFamily_of_entropy _ l hd ha hk hB (h.card_inside_le l) h.gap
    (h.entropy_fixed hN hX hsub) (fun _ => h.le_entropy ha hN hX hsub hloss)
    (h.card_sub_entropy_le l.pos hN hX hsize hloss)

end SixCycle
