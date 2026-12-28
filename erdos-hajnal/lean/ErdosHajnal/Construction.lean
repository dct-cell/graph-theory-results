module

public import ErdosHajnal.Criterion
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# The auxiliary graphs (Construction 3.1 and Lemma 3.2)
-/

@[expose] public section

open SimpleGraph Finset

namespace ErdosHajnal

variable {a d m e : ℕ} {Q : Finset (Fin e → ℤ)}

/-- The maps of Construction 3.1. Since the `j`th entry of `f_S(x)` depends only on `x j`, the maps
are given by functions `f S j : [m] → Q`. Only the sets `S` with `9 ≤ |S| ≤ 3 a + 9` are used. -/
abbrev Maps (d m : ℕ) (Q : Finset (Fin e → ℤ)) := Finset (Fin d) → Fin d → Fin m → ↥Q

/-- The tuple `f_S(x)`. -/
def Maps.app (f : Maps d m Q) (S : Finset (Fin d)) (x : Word d m) : Fin d → ↥Q :=
  fun j => f S j (x j)

/-- The conditions (a), (b), (c) in Step 1 of Construction 3.1. -/
def Special (a : ℕ) (f : Maps d m Q) (x y : Word d m) : Prop :=
  (9 ≤ #(agree x y) ∧ #(agree x y) ≤ 3 * a + 9) ∧
  (∀ R, R ⊂ agree x y → 9 ≤ #R → f.app R x = f.app R y) ∧
  ∃ w : Fin e → ℤ, w ≠ 0 ∧ ∀ j ∉ agree x y,
    (f.app (agree x y) y j : Fin e → ℤ) - f.app (agree x y) x j = w

theorem Special.symm {f : Maps d m Q} {x y : Word d m} (h : Special a f x y) :
    Special a f y x := by
  obtain ⟨h1, h2, w, hw, h3⟩ := h
  rw [agree_comm] at h1 h2 h3
  exact ⟨h1, fun R hR h9 => (h2 R hR h9).symm, -w, neg_ne_zero.2 hw, fun j hj => by
    rw [← h3 j hj, neg_sub]⟩

/-- Step 1 of Construction 3.1: the graph `G₀` on `[m]^d`. -/
def G₀ (a : ℕ) (f : Maps d m Q) : SimpleGraph (Word d m) where
  Adj x y := x ≠ y ∧ ¬ Special a f x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (f : Maps d m Q) : DecidableRel (G₀ a f).Adj := Classical.decRel _

theorem not_adj_iff {f : Maps d m Q} {x y : Word d m} (h : x ≠ y) :
    ¬ (G₀ a f).Adj x y ↔ Special a f x y := by
  simp [G₀, h]

/-- The squared Euclidean norm. -/
def normSq (v : Fin e → ℤ) : ℤ := ∑ i, v i ^ 2

/-- The quantities (5) are independent of `x ∈ V`. -/
def OnSpheres (a : ℕ) (f : Maps d m Q) (V : Finset (Word d m)) : Prop :=
  ∀ S : Finset (Fin d), 9 ≤ #S → #S ≤ 3 * a + 9 → ∀ j l, j < l → ∀ x ∈ V, ∀ y ∈ V,
    normSq (f.app S x j + f.app S x l : Fin e → ℤ) = normSq (f.app S y j + f.app S y l : Fin e → ℤ)

/-- Step 2 of Construction 3.1: `V` is a largest class, that is, a largest set on which the
quantities (5) are constant. -/
def IsLargest (a : ℕ) (f : Maps d m Q) (V : Finset (Word d m)) : Prop :=
  OnSpheres a f V ∧ ∀ V', OnSpheres a f V' → #V' ≤ #V

/-- The induced subgraph `G₁ = G₀[V]`. -/
def G₁ (a : ℕ) (f : Maps d m Q) (V : Finset (Word d m)) : SimpleGraph ↥V :=
  (G₀ a f).induce (V : Set (Word d m))

noncomputable instance (f : Maps d m Q) (V : Finset (Word d m)) : DecidableRel (G₁ a f V).Adj :=
  Classical.decRel _

/-- Three points of a sphere do not form an arithmetic progression with nonzero difference. -/
theorem normSq_progression {b w : Fin e → ℤ} (h1 : normSq b = normSq (b + w))
    (h2 : normSq (b + w) = normSq (b + w + w)) : w = 0 := by
  have h : normSq w = 0 := by
    have key : normSq b + normSq (b + w + w) = 2 * normSq (b + w) + 2 * normSq w := by
      unfold normSq
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    linarith
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h i (mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

variable {f : Maps d m Q}

/-- The first part of the proof of Lemma 3.2. -/
theorem slide_G₀ {u u' v : Word d m} (huu : (G₀ a f).Adj u u') (uv : Special a f u v)
    (uv' : Special a f u' v) (hs : agree u v ⊆ agree u' v) :
    agree u' v = agree u v ∧ f.app (agree u v) u' = f.app (agree u v) u := by
  obtain ⟨S, hS⟩ : ∃ S, S = agree u v := ⟨_, rfl⟩
  obtain ⟨a1, a2, w, hw, a3⟩ := uv
  obtain ⟨b1, b2, w', hw', b3⟩ := uv'
  rw [← hS] at a1 a2 a3 hs ⊢
  have huS : ∀ j ∈ S, u j = u' j := fun j hj =>
    (mem_agree.1 (hS ▸ hj)).trans (mem_agree.1 (hs hj)).symm
  -- (6)
  have small : ∀ R, R ⊂ S → 9 ≤ #R → f.app R u = f.app R u' := fun R hR h9 =>
    (a2 R hR h9).trans (b2 R (hR.trans_le hs) h9).symm
  -- the common difference of `u, u'` is `w - w'`, where `w' = 0` if `S ≠ S(u', v)`
  obtain ⟨w₁, h₁, h₂⟩ : ∃ w₁ : Fin e → ℤ, (w₁ ≠ 0 → agree u' v = S) ∧
      ∀ j ∉ S, (f.app S v j : Fin e → ℤ) - f.app S u' j = w₁ := by
    rcases hs.eq_or_ssubset with h | h
    · exact ⟨w', fun _ => h.symm, by rw [h]; exact b3⟩
    · exact ⟨0, fun h => absurd rfl h, fun j _ => by rw [b2 S h a1.1, sub_self]⟩
  have hdiff : ∀ j ∉ S, (f.app S u' j : Fin e → ℤ) - f.app S u j = w - w₁ := fun j hj => by
    rw [← a3 j hj, ← h₂ j hj]; abel
  have heq : w = w₁ := by
    by_contra hne
    have hne' : w - w₁ ≠ 0 := sub_ne_zero.2 hne
    have hSu : agree u u' = S := by
      ext j
      refine ⟨fun hj => ?_, fun hj => mem_agree.2 (huS j hj)⟩
      by_contra hjS
      refine hne' ((hdiff j hjS).symm.trans ?_)
      simp only [Maps.app, mem_agree.1 hj, sub_self]
    refine huu.2 ⟨hSu ▸ a1, hSu ▸ small, w - w₁, hne', hSu ▸ hdiff⟩
  subst heq
  refine ⟨h₁ hw, funext fun j => ?_⟩
  by_cases hj : j ∈ S
  · simp only [Maps.app, huS j hj]
  · exact Subtype.ext (sub_eq_zero.1 ((hdiff j hj).trans (sub_self w)))

variable {V : Finset (Word d m)}

theorem separates_G₁ : Separates (G₁ a f V) (fun S x => f.app S x.1) := by
  intro x y hxy hadj j hj he
  obtain ⟨-, -, w, hw, h⟩ := (not_adj_iff fun h => hxy (Subtype.ext h)).1 hadj
  exact hw ((h j hj).symm.trans (sub_eq_zero.2 (congrArg Subtype.val he.symm)))

theorem condTwo_G₁ : CondTwo (G₁ a f V) (fun S x => f.app S x.1) := by
  intro u u' v huu huv huv'
  by_cases h1 : u = v
  · subst h1; exact absurd huu.symm huv'
  by_cases h2 : u' = v
  · subst h2; exact absurd huu huv
  have uv := (not_adj_iff fun h => h1 (Subtype.ext h)).1 huv
  have uv' := (not_adj_iff fun h => h2 (Subtype.ext h)).1 huv'
  refine ⟨fun h => h.ne (slide_G₀ huu uv uv' h.le).1.symm,
    fun h => h.ne (slide_G₀ huu.symm uv' uv h.le).1.symm,
    fun h => (slide_G₀ huu uv uv' h.le).2.symm⟩

theorem condOne_G₁ (hV : OnSpheres a f V) : CondOne (G₁ a f V) := by
  -- no two different pairs agree at coordinates where exactly two of the vertices agree
  have key : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, Special a f y z → ∀ j l, x j = y j → y j ≠ z j →
      x l = z l → z l ≠ y l → False := by
    intro x hx y hy z hz hyz j l h1 h2 h3 h4
    obtain ⟨c1, -, w, hw, c3⟩ := hyz
    obtain ⟨S, hS⟩ : ∃ S, S = agree y z := ⟨_, rfl⟩
    rw [← hS] at c1 c3
    have hj : j ∉ S := by rw [hS, mem_agree]; exact h2
    have hl : l ∉ S := by rw [hS, mem_agree]; exact h4.symm
    have hjl : j ≠ l := by rintro rfl; exact h2 (h1.symm.trans h3)
    have e1 : (f.app S x j : Fin e → ℤ) = f.app S y j := by simp only [Maps.app, h1]
    have e2 : (f.app S x l : Fin e → ℤ) = f.app S y l + w := by
      rw [← c3 l hl]; simp only [Maps.app, h3]; abel
    have e3 : (f.app S z j : Fin e → ℤ) = f.app S y j + w := by rw [← c3 j hj]; abel
    have e4 : (f.app S z l : Fin e → ℤ) = f.app S y l + w := by rw [← c3 l hl]; abel
    have sph : ∀ x ∈ V, ∀ y ∈ V, normSq (f.app S x j + f.app S x l : Fin e → ℤ) =
        normSq (f.app S y j + f.app S y l : Fin e → ℤ) := by
      intro x hx y hy
      rcases lt_or_gt_of_ne hjl with h | h
      · exact hV S c1.1 c1.2 j l h x hx y hy
      · rw [add_comm (f.app S x j : Fin e → ℤ), add_comm (f.app S y j : Fin e → ℤ)]
        exact hV S c1.1 c1.2 l j h x hx y hy
    refine hw (normSq_progression (b := (f.app S y j + f.app S y l : Fin e → ℤ)) ?_ ?_)
    · rw [sph y hy x hx, e1, e2, add_assoc]
    · have := sph x hx z hz
      rw [e1, e2, e3, e4] at this
      convert this using 2 <;> abel
  intro x y z hxy hxz hyz axy axz ayz
  have sxy := (not_adj_iff fun h => hxy (Subtype.ext h)).1 axy
  have sxz := (not_adj_iff fun h => hxz (Subtype.ext h)).1 axz
  have syz := (not_adj_iff fun h => hyz (Subtype.ext h)).1 ayz
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  simp only at sxy sxz syz
  unfold Ordered
  -- if `x, y` is the agreeing pair at one coordinate, it is the only one
  by_cases c1 : ∃ j, x j = y j ∧ y j ≠ z j
  · obtain ⟨j, h1, h2⟩ := c1
    have n1 : ∀ l, x l = z l → z l = y l := fun l h => by
      by_contra h'; exact key x hx y hy z hz syz j l h1 h2 h h'
    have n2 : ∀ l, y l = z l → z l = x l := fun l h => by
      by_contra h'; exact key y hy x hx z hz sxz j l h1.symm (h1 ▸ h2) h h'
    have e : agree x z = agree y z := by
      ext l
      simp only [mem_agree]
      exact ⟨fun h => (n1 l h).symm, fun h => (n2 l h).symm⟩
    refine Or.inr (Or.inr ⟨e, fun l hl => mem_agree.2 ?_⟩)
    exact (mem_agree.1 (e ▸ hl)).trans (mem_agree.1 hl).symm
  by_cases c2 : ∃ j, x j = z j ∧ z j ≠ y j
  · obtain ⟨j, h1, h2⟩ := c2
    have n2 : ∀ l, y l = z l → x l = y l := fun l h => by
      by_contra h'
      exact key z hz x hx y hy sxy j l h1.symm (h1 ▸ h2) h.symm (Ne.symm h')
    push Not at c1
    have e : agree x y = agree y z := by
      ext l
      simp only [mem_agree]
      exact ⟨c1 l, n2 l⟩
    refine Or.inr (Or.inl ⟨e, fun l hl => mem_agree.2 ?_⟩)
    exact (mem_agree.1 (e ▸ hl)).trans (mem_agree.1 hl)
  · push Not at c1 c2
    have e : agree x y = agree x z := by
      ext l
      simp only [mem_agree]
      exact ⟨fun h => h.trans (c1 l h), fun h => h.trans (c2 l h)⟩
    exact Or.inl ⟨e, fun l hl => mem_agree.2 (c2 l (mem_agree.1 hl)).symm⟩

/-- **Lemma 3.2.** -/
theorem lemma_3_2 (hQ : Q.Nonempty) (hV : IsLargest a f V) :
    ¬ AdmitsRotation (G₁ a f V) ∧ (G₁ a f V).indepNum ≤ #Q ^ (3 * a + 1) := by
  have := hQ.to_subtype
  obtain ⟨h, h'⟩ := proposition_2_1 (separates_G₁ (V := V)) (condOne_G₁ hV.1) condTwo_G₁
  refine ⟨h, ?_⟩
  have h2 := h' (Icc 9 (3 * a + 9)) fun x y hxy hadj =>
    mem_Icc.2 ((not_adj_iff fun h => hxy (Subtype.ext h)).1 hadj).1
  rwa [Nat.card_Icc, Fintype.card_coe, show 3 * a + 9 + 1 - 9 = 3 * a + 1 by omega] at h2

end ErdosHajnal
