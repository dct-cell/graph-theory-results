module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Basic
public import SixCycle.Graph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Fixed distances and the number of vectors of values

The maps `f P u` have their values in `Grid E r`, a set with `q = r ^ E` elements. If `xy` is an
edge with label `(P, L)`, then the differences `f P u y - f P u x` for the blocks `u` outside `L`
are the multiples `(c u + 1) w` of one vector `w ≠ 0`, with different coefficients (`Along`).

* `FixedDistance.no_mixing`: suppose that on a set `V` of words the distances between the values
  `f P u x` and `f P v x` are constant, and let `x, y ∈ V` be as above. Then no word of `V` agrees
  with `x` on one of the blocks and with `y` on another one. This uses Behrend's idea that a line
  meets a sphere in at most two points.
* `exists_fixedDistance`: by the pigeonhole principle there is a large set `V` of this kind.
* `independent_lt`: consider a set of vectors with `b + 1` entries, namely the values at `b` blocks
  and a vertex of the graph `J`. If no two of them satisfy the conditions for an edge with a given
  label, then there are fewer than `(q / r ^ e) ^ (b + 1)` of them. For the proof we divide the
  vectors of values into classes: two of them are in the same class if their difference has the form
  above. By the properties of the allowed pairs and of `J`, only few vectors in each class occur
  together with many vertices of `J`.
-/

@[expose] public section

open Finset

namespace SixCycle

namespace Geo

variable {D E r t k kJ e : ℕ} {ι Ω α : Type}

/-! ### A third word -/

theorem distSq_cast (x y : Grid E r) :
    (distSq x y : ℝ) = ∑ i, (((x i).val : ℝ) - (y i).val) ^ 2 := by
  rw [distSq, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow]
  rcases le_total (x i).val (y i).val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_sq_comm]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

/-- A line meets a sphere in at most two points: if `w ≠ 0` and `0`, `a`, `b` are different, then
the vectors `v`, `v + a w`, `v + b w` do not all have the same length. -/
theorem not_three_on_sphere (v w : Fin E → ℝ) (hw : w ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (h₁ : ∑ i, (v i + a * w i) ^ 2 = ∑ i, v i ^ 2)
    (h₂ : ∑ i, (v i + b * w i) ^ 2 = ∑ i, v i ^ 2) : False := by
  have hpos : 0 < ∑ i, w i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have h : a * b * (a - b) * ∑ i, w i ^ 2 = 0 := by
    calc
      _ = b * (∑ i, (v i + a * w i) ^ 2 - ∑ i, v i ^ 2) -
          a * (∑ i, (v i + b * w i) ^ 2 - ∑ i, v i ^ 2) := by
        simp only [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)) hpos.ne' h

/-- Let `x` and `y` be as in `Along` with `w ≠ 0` and different coefficients, and let `j ≠ l`. If
`z j = x j` and `z l = y l`, then the distances between the entries `j` and `l` of `x`, of `y` and
of `z` are not all equal. Otherwise the vectors `x j - x l`, `y j - y l` and `x j - y l`, which are
three points of a line, would have the same length. -/
theorem no_mixing {c : ι → Fin D} (hc : Function.Injective c) {x y z : ι → Grid E r} {w : Dir E}
    (h : Along c x y w) (hw : w ≠ 0) {j l : ι} (hjl : j ≠ l)
    (hy : distSq (y j) (y l) = distSq (x j) (x l)) (hz : distSq (z j) (z l) = distSq (x j) (x l))
    (hzj : z j = x j) (hzl : z l = y l) : False := by
  let a : ℝ := (c j).val + 1
  let b : ℝ := (c l).val + 1
  have ha : a ≠ 0 := Nat.cast_add_one_ne_zero _
  have hb : b ≠ 0 := Nat.cast_add_one_ne_zero _
  have hab : a ≠ b := fun e => hjl (hc (Fin.ext (Nat.cast_injective (add_right_cancel e))))
  have hj (i : Fin E) : ((y j i).val : ℝ) = a * w i + (x j i).val := sub_eq_iff_eq_add.mp (h j i)
  have hl (i : Fin E) : ((y l i).val : ℝ) = b * w i + (x l i).val := sub_eq_iff_eq_add.mp (h l i)
  have hy' := congrArg (Nat.cast (R := ℝ)) hy
  have hz' := congrArg (Nat.cast (R := ℝ)) hz
  rw [hzj, hzl] at hz'
  rw [distSq_cast, distSq_cast] at hy' hz'
  refine not_three_on_sphere (fun i => ((x j i).val : ℝ) - (x l i).val) w hw
    (sub_ne_zero.mpr hab) (neg_ne_zero.mpr hb) ?_ (Eq.trans ?_ hy') (Eq.trans ?_ hz')
  · exact fun e => ha (by rw [sub_eq_iff_eq_add.mp e, neg_add_cancel])
  · exact sum_congr rfl fun i _ => by rw [hj, hl]; ring
  · exact sum_congr rfl fun i _ => by rw [hl]; ring

/-- Let the distances be constant on `V`, and let the values of `x, y ∈ V` at the blocks in `I`
differ by the multiples of a vector `w ≠ 0` as in `Along`. Then no `z ∈ V` agrees with `x` on one of
these blocks and with `y` on another one. -/
theorem FixedDistance.no_mixing {rowSets : Finset (Finset (Finset Ω))}
    {indices : Finset (Finset Ω) → Finset (Finset Ω)} {f : Maps Ω α (Grid E r)}
    {V : Finset (Ω → α)} (hd : FixedDistance rowSets indices f V) (hloc : IsLocal f)
    {P : Finset (Finset Ω)} (hP : P ∈ rowSets) {I : Finset (Finset Ω)} (hI : I ⊆ indices P)
    {c : ↥I → Fin D} (hc : Function.Injective c) {x y z : Ω → α} (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) {w : Dir E} (hw : w ≠ 0)
    (h : Along c (fun i => f P i x) (fun i => f P i y) w) {j l : Finset Ω} (hj : j ∈ I)
    (hl : l ∈ I) (hjl : j ≠ l) (hzj : ∀ u ∈ j, z u = x u) (hzl : ∀ u ∈ l, z u = y u) : False :=
  Geo.no_mixing (z := fun i : ↥I => f P i z) hc h hw (j := ⟨j, hj⟩) (l := ⟨l, hl⟩)
    (fun e => hjl (congrArg Subtype.val e)) (hd P hP j (hI hj) l (hI hl) y hy x hx)
    (hd P hP j (hI hj) l (hI hl) z hz x hx) (hloc P j z x hzj) (hloc P l z y hzl)

/-! ### A large set of words with fixed distances -/

theorem distSq_le (x y : Grid E r) : distSq x y ≤ E * r ^ 2 := by
  refine (sum_le_card_nsmul _ _ (r ^ 2) fun i _ => ?_).trans ?_
  · apply Nat.pow_le_pow_left
    rw [Nat.dist_eq_max_sub_min]
    exact (Nat.sub_le _ _).trans (max_le (x i).isLt.le (y i).isLt.le)
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]

/-- The pigeonhole principle: some fiber `K` of a map `f : A → B` satisfies `|A| ≤ |B| |K|`. -/
theorem exists_constant_subset {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → B) :
    ∃ K : Finset A, Fintype.card A ≤ Fintype.card B * K.card ∧
      ∀ x ∈ K, ∀ y ∈ K, f x = f y := by
  classical
  obtain ⟨b, -, hb⟩ := univ.exists_max_image (fun b => (univ.filter fun a => f a = b).card)
    univ_nonempty
  refine ⟨univ.filter fun a => f a = b, ?_,
    fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to (fun _ _ => mem_univ _) _ hb

/-- The distances under consideration are indexed by a set of rows `P` and two elements of
`indices P`. -/
abbrev DistanceIndex (rowSets : Finset (Finset (Finset Ω)))
    (indices : Finset (Finset Ω) → Finset (Finset Ω)) :=
  Σ P : ↥rowSets, ↥(indices P) × ↥(indices P)

theorem card_distanceIndex_le (rowSets : Finset (Finset (Finset Ω)))
    (indices : Finset (Finset Ω) → Finset (Finset Ω)) {W : ℕ}
    (hw : ∀ P ∈ rowSets, (indices P).card ≤ W) :
    Fintype.card (DistanceIndex rowSets indices) ≤ rowSets.card * W ^ 2 := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (W ^ 2) fun P _ => ?_).trans ?_
  · rw [Fintype.card_prod, Fintype.card_coe, ← sq]
    exact Nat.pow_le_pow_left (hw _ P.property) _
  · rw [card_univ, Fintype.card_coe, smul_eq_mul]

/-- There is a set `V` of words on which all distances are constant such that the number of all
words is at most `(E * r ^ 2 + 1) ^ (rowSets.card * W ^ 2)` times the size of `V`. Here `W` is an
upper bound for the sizes of the sets `indices P`. -/
theorem exists_fixedDistance [Fintype Ω] [Fintype α]
    (rowSets : Finset (Finset (Finset Ω)))
    (indices : Finset (Finset Ω) → Finset (Finset Ω))
    (f : Maps Ω α (Grid E r)) {W : ℕ}
    (hw : ∀ P ∈ rowSets, (indices P).card ≤ W) :
    ∃ V : Finset (Ω → α), FixedDistance rowSets indices f V ∧
      Fintype.card α ^ Fintype.card Ω ≤ (E * r ^ 2 + 1) ^ (rowSets.card * W ^ 2) * V.card := by
  classical
  let dist (x : Ω → α) (i : DistanceIndex rowSets indices) : Fin (E * r ^ 2 + 1) :=
    ⟨distSq (f i.1 i.2.1 x) (f i.1 i.2.2 x), Nat.lt_succ_of_le (distSq_le _ _)⟩
  obtain ⟨V, hV, hv⟩ := exists_constant_subset dist
  refine ⟨V, fun P hP j hj l hl x hx y hy => ?_, ?_⟩
  · exact congrArg Fin.val (congrFun (hv x hx y hy) ⟨⟨P, hP⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩)
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin] at hV
    exact hV.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _)
      (card_distanceIndex_le _ _ hw)))

/-! ### The number of vectors of values -/

/-- Vectors in one class. Let `s` be a set of pairs that consist of a vector of values and a vertex
of the graph `H`, and suppose that all the vectors belong to the same class. If no two elements of
`s` form an allowed pair and are joined by an edge of `H` of colour `c₀`, then
`|s| ≤ k q + q kJ`, where `q = r ^ E`. The map `extend` extends a vector of values to all indices in
`J`. -/
theorem card_class_le [Fintype ι] {P I J C : Type} (c : ι → Fin D) (p : ι)
    (A : AllowedPairs P I J (Dir E) (Grid E r) (pivots D E r) k)
    (H : ColouredGraph C (Grid E r) kJ) (P₀ : P) (record : I → Grid E r) (c₀ : C)
    (extend : (ι → Grid E r) → J → Grid E r) (s : Finset ((ι → Grid E r) × Grid E r))
    (hclass : ∀ x ∈ s, ∀ y ∈ s, project c p x.1 = project c p y.1)
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      A.ok P₀ w record (extend x.1) (extend y.1) → H.rel x.2 y.2 c₀ → False) :
    s.card ≤ k * r ^ E + r ^ E * kJ := by
  classical
  -- the vectors `x` that occur, and the set `Y x` of the vertices that occur with `x`
  let X := s.image Prod.fst
  let Y (x : ι → Grid E r) := (s.filter fun a => a.1 = x).image Prod.snd
  have hY {x : ι → Grid E r} {a : Grid E r} (h : a ∈ Y x) : (x, a) ∈ s := by
    obtain ⟨⟨x', a⟩, h', rfl⟩ := mem_image.mp h
    obtain ⟨hs, rfl⟩ := mem_filter.mp h'
    exact hs
  have hX : ∀ x ∈ X, ∀ y ∈ X, project c p x = project c p y := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    exact hclass x' hx' y' hy'
  have hcard : s.card = ∑ x ∈ X, (Y x).card := by
    rw [card_eq_sum_card_image Prod.fst s]
    refine sum_congr rfl fun x _ => (card_image_of_injOn fun a ha b hb hab => ?_).symm
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  -- fewer than `k + 1` vectors occur with at least `kJ` vertices
  let big := X.filter fun x => kJ ≤ (Y x).card
  have hbig : big.card ≤ k := by
    by_contra! hk
    let ψ (x : ι → Grid E r) := scaled (c p) (x p)
    have hψ : Set.InjOn ψ (X : Set (ι → Grid E r)) := fun x hx y hy h =>
      eq_of_scaled_eq c p (hX x hx y hy) h
    obtain ⟨x₀, -⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
    have : Nonempty (ι → Grid E r) := ⟨x₀⟩
    obtain ⟨u, hu, v, hv, hne, hok⟩ := A.rich P₀ record (big.image ψ)
      (fun v => extend (Function.invFunOn ψ X v)) (fun v hv => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hv
        exact scaled_mem_pivots _ _) (by
        rw [card_image_of_injOn (hψ.mono (coe_subset.mpr (filter_subset _ _)))]
        exact hk.le)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨hxX, hxY⟩ := mem_filter.mp hx
    obtain ⟨hyX, hyY⟩ := mem_filter.mp hy
    obtain ⟨a, ha, b, hb, hab⟩ := H.rich (Y x) (Y y) c₀ hxY hyY
    obtain ⟨w, hw, hxy⟩ := direction_of_collision c p (hX x hxX y hyX)
      (fun h => hne (congrArg ψ h))
    have hyx : ψ y - ψ x = w := hxy.scaled_sub p
    rw [hψ.leftInvOn_invFunOn hxX, hψ.leftInvOn_invFunOn hyX, hyx] at hok
    exact hind (x, a) (hY ha) (y, b) (hY hb) w hw hxy hok hab
  rw [hcard, ← sum_filter_add_sum_filter_not X fun x => kJ ≤ (Y x).card]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ (r ^ E) fun x _ => ?_).trans (Nat.mul_le_mul_right _ hbig)
    simpa only [card_grid] using card_le_univ (Y x)
  · refine (sum_le_card_nsmul _ _ kJ fun x hx => ?_).trans (Nat.mul_le_mul_right _
      ((card_filter_le _ _).trans (card_le_of_project_eq c p X hX)))
    exact le_of_not_ge (mem_filter.mp hx).2

/-- The numerical estimate for all classes together. There are at most
`(2 * D * r + 1) ^ (E * (b - 1))` classes, and each of them contributes at most
`k * r ^ E + r ^ E * t ^ 19`. -/
theorem classes_mul_lt {b : ℕ} (hr : 1 < r) (hb : 0 < b) (hD : b ≤ D) (he : 0 < e)
    (hE : E = 1000 * D * e) (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t) :
    (2 * D * r + 1) ^ (E * (b - 1)) * (k * r ^ E + r ^ E * t ^ 19) <
      (r ^ E / r ^ e) ^ (b + 1) := by
  obtain ⟨b, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hD' : 0 < D := hb.trans_le hD
  have hDe : 0 < D * e := Nat.mul_pos hD' he
  have ht' : t = r ^ (50 * D * e) := by
    apply Nat.pow_left_injective (show 20 ≠ 0 by decide)
    change t ^ 20 = (r ^ (50 * D * e)) ^ 20
    rw [ht, ← pow_mul, hE]
    congr 1
    ring
  have h₁ : (2 * D * r + 1) ^ (E * b) ≤ r ^ (E * b + 1) := by
    have hbase : 2 * D * r + 1 ≤ r * (3 * D) := by
      have : 0 < D * r := Nat.mul_pos hD' (by omega)
      rw [Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc]
      omega
    calc
      _ ≤ (r * (3 * D)) ^ (E * b) := Nat.pow_le_pow_left hbase _
      _ = r ^ (E * b) * (3 * D) ^ (E * b) := mul_pow _ _ _
      _ ≤ r ^ (E * b) * r := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (by omega))).trans hu)
      _ = _ := (pow_succ _ _).symm
  have h₂ : k * r ^ E + r ^ E * t ^ 19 ≤ r ^ (E + 950 * D * e + 1) := by
    calc
      _ ≤ t ^ 19 * r ^ E + r ^ E * t ^ 19 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk.trans (Nat.le_self_pow (by decide) _))) _
      _ = r ^ E * t ^ 19 * 2 := by ring
      _ ≤ r ^ E * t ^ 19 * r := Nat.mul_le_mul_left _ hr
      _ = _ := by rw [ht', ← pow_mul, ← pow_add, ← pow_succ]; congr 1; ring
  have heE : e ≤ E := hE ▸ Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_sub_cancel, Nat.pow_div heE (by omega), ← pow_mul]
  refine (Nat.mul_le_mul h₁ h₂).trans_lt ?_
  rw [← pow_add]
  refine Nat.pow_lt_pow_right hr ?_
  have h₃ : e * (b + 1 + 1) ≤ D * e + D * e := by
    rw [Nat.mul_succ, Nat.mul_comm e]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hD) (Nat.le_mul_of_pos_left _ hD')
  have h₄ : E * (b + 1 + 1) = E * b + 2 * E := by ring
  rw [Nat.sub_mul, h₄]
  rw [Nat.mul_assoc] at hE ⊢
  omega

/-- The number of vectors. Let `s` be a set of pairs that consist of a vector of values, indexed by
`ι`, and a vertex of the graph `H`. If no two elements of `s` differ in the first component as in
`Along`, form an allowed pair and are joined by an edge of `H` of colour `c₀`, then `s`
has fewer than `(q / r ^ e) ^ (b + 1)` elements, where `q = r ^ E` and `b` is the size of `ι`. The
map `extend` extends a vector of values to all indices in `J`. -/
theorem independent_lt [Fintype ι] [DecidableEq ι] {P I J C : Type} (c : ι → Fin D) (p : ι)
    (A : AllowedPairs P I J (Dir E) (Grid E r) (pivots D E r) k)
    (H : ColouredGraph C (Grid E r) (t ^ 19))
    (P₀ : P) (record : I → Grid E r) (c₀ : C)
    (extend : (ι → Grid E r) → J → Grid E r)
    (s : Finset ((ι → Grid E r) × Grid E r))
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      A.ok P₀ w record (extend x.1) (extend y.1) → H.rel x.2 y.2 c₀ → False)
    (hr : 1 < r) (hD : Fintype.card ι ≤ D)
    (he : 0 < e) (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t) :
    s.card < (r ^ E / r ^ e) ^ (Fintype.card ι + 1) := by
  refine lt_of_le_of_lt ?_
    (classes_mul_lt hr (Fintype.card_pos_iff.mpr ⟨p⟩) hD he hE hu ht hk)
  rw [← card_projection D E r p, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun x => project c p x.1)
    (fun _ _ => mem_univ _) _ fun a _ => ?_
  refine card_class_le c p A H P₀ record c₀ extend _ (fun x hx y hy => ?_)
    fun x hx y hy => hind x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end Geo

end SixCycle
