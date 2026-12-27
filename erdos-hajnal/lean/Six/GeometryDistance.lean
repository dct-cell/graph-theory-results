module

public import Six.GeometryDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-! Common distance records and exclusion of mixed copies at a fixed level. -/

@[expose] public section

namespace Six.Geo

open Finset
open scoped Classical

variable {D E r : ℕ} {ι Ω α : Type}

theorem distSq_le (x y : Grid E r) : distSq x y ≤ E * r ^ 2 := by
  refine (sum_le_card_nsmul _ _ (r ^ 2) ?_).trans ?_
  · intro i _
    apply Nat.pow_le_pow_left
    rw [Nat.dist_eq_max_sub_min]
    exact (Nat.sub_le _ _).trans (max_le (x i).isLt.le (y i).isLt.le)
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]

theorem distSq_cast (x y : Grid E r) : (distSq x y : ℝ) =
    ∑ i, (((x i).val : ℝ) - ((y i).val : ℝ)) ^ 2 := by
  rw [distSq, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_pow]
  rcases le_total (x i).val (y i).val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_sq_comm]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

private theorem large_fiber {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → B) : ∃ K : Finset A, Fintype.card A ≤ Fintype.card B * K.card ∧
      ∀ x ∈ K, ∀ y ∈ K, f x = f y := by
  let T := fun b => univ.filter fun a => f a = b
  obtain ⟨b, -, hb⟩ := univ.exists_max_image (fun a => (T a).card) univ_nonempty
  refine ⟨T b, ?_, fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  calc
    Fintype.card A = ∑ a, (T a).card :=
      card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    _ ≤ Fintype.card B * (T b).card := sum_le_card_nsmul _ _ _ hb


abbrev RecIdx (labels : Finset (Finset (Finset Ω)))
    (pos : Finset (Finset Ω) → Finset (Finset Ω)) :=
  Σ P : ↥labels, ↥(pos P) × ↥(pos P)

theorem recIdx_card_le (labels : Finset (Finset (Finset Ω)))
    (pos : Finset (Finset Ω) → Finset (Finset Ω)) {W : ℕ}
    (hw : ∀ P ∈ labels, (pos P).card ≤ W) :
    Fintype.card (RecIdx labels pos) ≤ labels.card * W ^ 2 := by
  unfold RecIdx
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ↥labels, W ^ 2 := by
      apply sum_le_sum
      intro P _
      rw [Fintype.card_prod, Fintype.card_coe, ← sq]
      exact Nat.pow_le_pow_left (hw _ P.property) _
    _ = labels.card * W ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

theorem exists_fixedDistance [Fintype Ω] [Fintype α]
    (labels : Finset (Finset (Finset Ω)))
    (pos : Finset (Finset Ω) → Finset (Finset Ω))
    (f : UniformTable Ω α (Grid E r)) {W : ℕ}
    (hw : ∀ P ∈ labels, (pos P).card ≤ W) :
    ∃ V : Finset (Ω → α), FixedDistance labels pos f V ∧
      Fintype.card α ^ Fintype.card Ω ≤ (E * r ^ 2 + 1) ^ (labels.card * W ^ 2) * V.card := by
  let recd : (Ω → α) → RecIdx labels pos → Fin (E * r ^ 2 + 1) :=
    fun x i => ⟨distSq (f i.1 i.2.1 x) (f i.1 i.2.2 x), Nat.lt_succ_of_le (distSq_le _ _)⟩
  obtain ⟨V, hV, hv⟩ := large_fiber recd
  refine ⟨V, ?_, ?_⟩
  · intro P hp j hj l hl x hx y hy
    exact congrArg Fin.val (congrFun (hv x hx y hy) ⟨⟨P, hp⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩)
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin] at hV
    exact hV.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (Nat.succ_pos _) (recIdx_card_le _ _ hw)))

private theorem line_sphere (v w : Fin E → ℝ) (hw : w ≠ 0) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₁ : (∑ i, (v i + a * w i) ^ 2) = ∑ i, v i ^ 2)
    (h₂ : (∑ i, (v i + b * w i) ^ 2) = ∑ i, v i ^ 2) : False := by
  have hp : 0 < ∑ i, (w i) ^ 2 := by
    have hex : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (w j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have h : a * b * (a - b) * (∑ i, w i ^ 2) = 0 := by
    calc
      _ = b * ((∑ i, (v i + a * w i) ^ 2) - ∑ i, v i ^ 2)
          - a * ((∑ i, (v i + b * w i) ^ 2) - ∑ i, v i ^ 2) := by
            simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)) hp.ne' h

/-- Mixing one changed entry from each endpoint would give three roots. -/
theorem no_mixing {c : ι → Fin D} (hc : Function.Injective c)
    {x y z : ι → Grid E r} {w : Dir E}
    (h : Along c x y w) (hw : w ≠ 0) {j l : ι} (hjl : j ≠ l)
    (hy : distSq (y j) (y l) = distSq (x j) (x l))
    (hz : distSq (z j) (z l) = distSq (x j) (x l))
    (hzj : z j = x j) (hzl : z l = y l) : False := by
  let v : Dir E := fun i => ((x j i).val : ℝ) - (x l i).val
  let a : ℝ := (c j).val + 1
  let b : ℝ := (c l).val + 1
  have ha : a ≠ 0 := Nat.cast_add_one_ne_zero _
  have hb : b ≠ 0 := Nat.cast_add_one_ne_zero _
  have hab : a ≠ b := fun e => hjl (hc (Fin.ext (Nat.cast_injective (add_right_cancel e))))
  have hj' (i : Fin E) : ((y j i).val : ℝ) = a * w i + (x j i).val :=
    sub_eq_iff_eq_add.mp (h j i)
  have hl' (i : Fin E) : ((y l i).val : ℝ) = b * w i + (x l i).val :=
    sub_eq_iff_eq_add.mp (h l i)
  apply line_sphere v w hw (a - b) (-b) (sub_ne_zero.mpr hab) (neg_ne_zero.mpr hb)
  · intro e
    exact ha (by rw [sub_eq_iff_eq_add.mp e, neg_add_cancel])
  · have hd := congrArg (fun n : ℕ => (n : ℝ)) hy
    simp only [distSq_cast] at hd
    refine Eq.trans ?_ hd
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [hj', hl']
    ring
  · have hd := congrArg (fun n : ℕ => (n : ℝ)) hz
    simp only [distSq_cast, hzj, hzl] at hd
    refine Eq.trans ?_ hd
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [hl']
    ring

theorem FixedDistance.no_mixing
    {labels : Finset (Finset (Finset Ω))}
    {pos : Finset (Finset Ω) → Finset (Finset Ω)}
    {f : UniformTable Ω α (Grid E r)} {V : Finset (Ω → α)}
    (hd : FixedDistance labels pos f V) (hloc : UniformLocal f)
    {P : Finset (Finset Ω)} (hp : P ∈ labels)
    {I : Finset (Finset Ω)} (hi : I ⊆ pos P)
    {c : ↥I → Fin D} (hc : Function.Injective c)
    {x y z : Ω → α} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    {w : Dir E} (hw : w ≠ 0)
    (he : Along c (fun i => f P i x) (fun i => f P i y) w)
    {j l : Finset Ω} (hj : j ∈ I) (hl : l ∈ I) (hjl : j ≠ l)
    (hzj : ∀ u ∈ j, z u = x u) (hzl : ∀ u ∈ l, z u = y u) : False := by
  exact Geo.no_mixing (z := fun i : ↥I => f P i z) hc he hw
    (j := ⟨j, hj⟩) (l := ⟨l, hl⟩) (fun e => hjl (congrArg Subtype.val e))
    (hd P hp j (hi hj) l (hi hl) y hy x hx)
    (hd P hp j (hi hj) l (hi hl) z hz x hx)
    (hloc P j z x hzj) (hloc P l z y hzl)

end Six.Geo
