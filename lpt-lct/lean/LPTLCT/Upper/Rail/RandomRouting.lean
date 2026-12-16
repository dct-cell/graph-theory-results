module

public import LPTLCT.Upper.Mixing
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

section

/-!
# Disjoint connections in a piece

The terminal set includes any auxiliary waypoints. Endpoint multiplicities are
counted with repetition. We only require the interiors to be pairwise disjoint.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

variable {V : Type*} [DecidableEq V]

/-- Pairs of distinct terminals with multiplicities at most two can be
connected by simple paths with pairwise disjoint, nonempty interiors off
the terminal set. The index type may be empty. -/
def Routable (G : SimpleGraph V) (S : Finset V)
    (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (a b : I → V),
    (∀ i, a i ∈ S) →
    (∀ i, b i ∈ S) →
    (∀ i, a i ≠ b i) →
    (∀ v, (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2) →
    ∃ p : ∀ i, G.Walk (a i) (b i),
      (∀ i, (p i).IsPath) ∧
      (∀ i, 2 ≤ (p i).length) ∧
      (∀ i, Disjoint ((p i).support.toFinset \ {a i, b i}) S) ∧
      (∀ i j, i ≠ j → Disjoint ((p i).support.toFinset \ {a i, b i})
        ((p j).support.toFinset \ {a j, b j}))

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Finite laws for the local lemma

We work with unnormalised event masses. The only independence calculation
needed for the local lemma is resampling a single coordinate, proved by
swapping this coordinate with a fresh independent draw.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset
open scoped Classical
noncomputable section

variable {Ω I : Type*} [Fintype Ω]

/-- Mass of an event under a finite real weight. -/
def mass (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

theorem mass_eq (w : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    mass w E = ∑ x, if E x then w x else 0 := by
  exact sum_congr rfl fun x _ => (ite_eq_ite (E x) (w x) 0).2 trivial

variable {w : Ω → ℝ} {A B C : Ω → Prop}

private theorem branch_nonneg {P : Prop} [Decidable P] {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (if P then x else y) := by
  split <;> assumption

theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) : 0 ≤ mass w E :=
  sum_nonneg fun x _ => branch_nonneg (hw x) le_rfl

theorem mass_mono (hw : ∀ x, 0 ≤ w x) (h : ∀ x, A x → B x) :
    mass w A ≤ mass w B := by
  apply sum_le_sum
  intro x _
  by_cases hx : A x
  · simp only [ite_eq_left hx, ite_eq_left (h x hx), le_refl]
  · exact (ite_eq_right hx).le.trans (branch_nonneg (hw x) le_rfl)

theorem mass_union (hw : ∀ x, 0 ≤ w x) (h : ∀ x, A x → B x ∨ C x) :
    mass w A ≤ mass w B + mass w C := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : A x
  · rw [ite_eq_left hx]
    rcases h x hx with hb | hc
    · rw [ite_eq_left hb]
      exact le_add_of_nonneg_right (branch_nonneg (hw x) le_rfl)
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_left (branch_nonneg (hw x) le_rfl)
  · rw [ite_eq_right hx]
    exact add_nonneg (branch_nonneg (hw x) le_rfl) (branch_nonneg (hw x) le_rfl)

/-- Union bound for a finite cover. -/
theorem mass_cover {J : Type*} (hw : ∀ x, 0 ≤ w x) (T : Finset J) (E : J → Ω → Prop)
    (h : ∀ x, A x → ∃ j ∈ T, E j x) : mass w A ≤ ∑ j ∈ T, mass w (E j) := by
  unfold mass
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro x _
  have hn : ∀ j ∈ T, 0 ≤ (if E j x then w x else 0) :=
    fun _ _ => branch_nonneg (hw x) le_rfl
  by_cases hx : A x
  · obtain ⟨j, hj, hE⟩ := h x hx
    rw [ite_eq_left hx]
    simpa only [ite_eq_left hE] using single_le_sum hn hj
  · rw [ite_eq_right hx]
    exact sum_nonneg hn

theorem exists_of_mass_pos (h : 0 < mass w A) : ∃ x, 0 < w x ∧ A x := by
  by_contra! hh
  apply h.not_ge
  apply sum_nonpos
  intro x _
  by_cases hx : A x
  · rw [ite_eq_left hx]
    exact le_of_not_gt fun hw => hh x hw hx
  · rw [ite_eq_right hx]

variable [Fintype I] [DecidableEq I]

/-- Joint weight of all independent draws. -/
def joint (p : I → Ω → ℝ) (x : I → Ω) : ℝ := ∏ i, p i (x i)

omit [Fintype Ω] [DecidableEq I] in
theorem joint_nonneg {p : I → Ω → ℝ} (hp : ∀ i a, 0 ≤ p i a) :
    ∀ x, 0 ≤ joint p x :=
  fun _ => prod_nonneg fun i _ => hp i _

theorem joint_one {p : I → Ω → ℝ} (row : ∀ i, ∑ a, p i a = 1) :
    ∑ x, joint p x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum p]
  simp [row]

omit [Fintype Ω] [DecidableEq I] in
theorem joint_pos_at {p : I → Ω → ℝ} {x : I → Ω} (hp : ∀ i a, 0 ≤ p i a)
    (hx : 0 < joint p x) (i : I) : 0 < p i (x i) := by
  refine lt_of_le_of_ne (hp i _) fun hi => hx.ne' ?_
  exact prod_eq_zero (mem_univ i) hi.symm

/-- Swap coordinate `i` with the fresh draw. -/
private def swapDraw (i : I) : Ω × (I → Ω) ≃ Ω × (I → Ω) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv := by
    rintro ⟨a, x⟩
    simp [Function.update_idem, Function.update_eq_self]
  right_inv := by
    rintro ⟨a, x⟩
    simp [Function.update_idem, Function.update_eq_self]

omit [Fintype Ω] in
private theorem joint_swap (p : I → Ω → ℝ) (i : I) (x : I → Ω) (a : Ω) :
    p i (x i) * joint p (Function.update x i a) = p i a * joint p x := by
  have hr : (∏ j ∈ univ.erase i, p j (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, p j (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold joint
  rw [← mul_prod_erase univ (fun j => p j (Function.update x i a j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => p j (x j)) (mem_univ i), hr, Function.update_self]
  ring

/-- The product law is unchanged after resampling one coordinate. -/
theorem resample {p : I → Ω → ℝ} (row : ∀ i, ∑ a, p i a = 1) (i : I)
    (E : (I → Ω) → Prop) :
    mass (joint p) E =
      ∑ a, p i a * mass (joint p) (fun x => E (Function.update x i a)) := by
  let g : Ω × (I → Ω) → ℝ := fun q => p i q.1 * (if E q.2 then joint p q.2 else 0)
  calc
    _ = ∑ q, g q := by
      rw [Fintype.sum_prod_type]
      simp only [g, ← mul_sum, ← sum_mul, row, one_mul, mass]
    _ = ∑ q, g (swapDraw i q) := ((swapDraw i).sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      unfold mass
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      change p i (x i) * (if E (Function.update x i a)
        then joint p (Function.update x i a) else 0) = _
      split
      · exact joint_swap p i x a
      · simp

/-- Independence from every event insensitive to the given coordinate. -/
theorem independent {p : I → Ω → ℝ} (row : ∀ i, ∑ a, p i a = 1) (i : I)
    (E : (I → Ω) → Prop) (F : Ω → Prop)
    (h : ∀ x a, E (Function.update x i a) ↔ E x) :
    mass (joint p) (fun x => E x ∧ F (x i)) = mass (p i) F * mass (joint p) E := by
  rw [resample row i]
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases ha : F a <;> simp [Function.update_self, ha, h]

end
end LargeTransversals.Upper.LocalLemma

end

section

/-!
# A finite local lemma for disjoint supports

Given the choices on a set of indices, call them safe if they avoid a
forbidden set and are pairwise disjoint. We prove inductively that extending
a set of indices by one costs at most half its safe mass. For a fixed vertex
we first delete the index responsible for visiting that vertex. Independence
and the inductive bound show that its load among safe choices increases by
at most a factor of two. Resampling the new index then proves the induction
step by two union bounds.

All inequalities are stated without division, so no conditional measure or
prior assumption of positive safe mass is needed.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset
noncomputable section

variable {I V Ω : Type*} (U : Ω → Finset V) (S : Finset V)

/-- No marked position in the forbidden set, and no shared marked position. -/
def Safe (T : Finset I) (x : I → Ω) : Prop :=
  (∀ i ∈ T, Disjoint S (U (x i))) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (U (x i)) (U (x j))

/-- Some index in `T` marks `v`. -/
def Occupied (T : Finset I) (v : V) (x : I → Ω) : Prop :=
  ∃ j ∈ T, v ∈ U (x j)

theorem Safe.restrict {U : Ω → Finset V} {S : Finset V} {R T : Finset I} {x : I → Ω}
    (h : Safe U S T x) (hR : R ⊆ T) : Safe U S R x :=
  ⟨fun i hi => h.1 i (hR hi), fun i hi j hj => h.2 i (hR hi) j (hR hj)⟩

variable [DecidableEq I] {T : Finset I} {i : I}

private theorem update_safe (hi : i ∉ T) (x : I → Ω) (a : Ω) :
    Safe U S T (Function.update x i a) ↔ Safe U S T x := by
  have hr (j) (hj : j ∈ T) : Function.update x i a j = x j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun j hj => ?_, fun j hj k hk e => ?_⟩
    · simpa only [hr j hj] using h₁ j hj
    · simpa only [hr j hj, hr k hk] using h₂ j hj k hk e
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun j hj => ?_, fun j hj k hk e => ?_⟩
    · rw [hr j hj]
      exact h₁ j hj
    · rw [hr j hj, hr k hk]
      exact h₂ j hj k hk e

private theorem update_occupied (hi : i ∉ T) (x : I → Ω) (a : Ω) (v : V) :
    Occupied U T v (Function.update x i a) ↔ Occupied U T v x := by
  unfold Occupied
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

private theorem safe_insert_or_hit (i : I) (T : Finset I) (x : I → Ω)
    (h : Safe U S T x) :
    Safe U S (insert i T) x ∨ (Safe U S T x ∧ ¬Disjoint S (U (x i))) ∨
      (Safe U S T x ∧ ∃ v ∈ U (x i), Occupied U T v x) := by
  by_cases hS : Disjoint S (U (x i))
  · by_cases hB : ∃ v ∈ U (x i), Occupied U T v x
    · exact Or.inr (Or.inr ⟨h, hB⟩)
    have hd (j) (hj : j ∈ T) : Disjoint (U (x i)) (U (x j)) :=
      disjoint_left.mpr fun v hv hvj => hB ⟨v, hv, j, hj, hvj⟩
    left
    constructor
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hS
      · exact h.1 j hj
    · intro j hj0 k hk0 hne
      rcases mem_insert.mp hj0 with rfl | hj <;> rcases mem_insert.mp hk0 with rfl | hk
      · exact (hne rfl).elim
      · exact hd k hk
      · exact (hd j hj).symm
      · exact h.2 j hj k hk hne
  · exact Or.inr (Or.inl ⟨h, hS⟩)

variable [Fintype I] [Fintype Ω] {w : I → Ω → ℝ} {a b : ℝ} {K : ℕ}

/-- Probability of no local or pairwise violation among the indices in `T`. -/
def safeMass (w : I → Ω → ℝ) (T : Finset I) : ℝ :=
  mass (joint w) (Safe U S T)

/-- The one-coordinate estimate used in the induction, in unnormalised form. -/
private theorem conditioned_load
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (load : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b)
    (ih : ∀ j ∈ T, safeMass U S w (T.erase j) ≤ 2 * safeMass U S w T)
    (v : V) :
    mass (joint w) (fun x => Safe U S T x ∧ Occupied U T v x) ≤
      2 * b * safeMass U S w T := by
  let F : Ω → Prop := fun x => v ∈ U x
  have hW := joint_nonneg hn
  have hZ : 0 ≤ safeMass U S w T := mass_nonneg hW _
  calc
    _ ≤ ∑ j ∈ T, mass (joint w)
        (fun x => Safe U S (T.erase j) x ∧ F (x j)) := by
      refine mass_cover hW T (fun j x => Safe U S (T.erase j) x ∧ F (x j)) ?_
      rintro x ⟨h, j, hj, hv⟩
      exact ⟨j, hj, h.restrict (erase_subset _ _), hv⟩
    _ ≤ ∑ j ∈ T, mass (w j) F * (2 * safeMass U S w T) := by
      apply sum_le_sum
      intro j hj
      rw [independent row j (Safe U S (T.erase j)) F
        (update_safe U S (notMem_erase j T))]
      exact mul_le_mul_of_nonneg_left (ih j hj) (mass_nonneg (hn j) _)
    _ = (∑ j ∈ T, mass (w j) F) * (2 * safeMass U S w T) := (sum_mul ..).symm
    _ ≤ b * (2 * safeMass U S w T) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun j _ _ => mass_nonneg (hn j) F)).trans (load v)
    _ = _ := by ring

/-- Expose a fresh list and bound the conditional probability of hitting any
of its at most `K` vertices by another list. -/
private theorem collision
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (size : ∀ x, (U x).card ≤ K) (hb : 0 ≤ b)
    (load : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b)
    (ih : ∀ j ∈ T, safeMass U S w (T.erase j) ≤ 2 * safeMass U S w T)
    (hi : i ∉ T) :
    mass (joint w) (fun x => Safe U S T x ∧ ∃ v ∈ U (x i), Occupied U T v x) ≤
      2 * K * b * safeMass U S w T := by
  have hW := joint_nonneg hn
  have hZ : 0 ≤ safeMass U S w T := mass_nonneg hW _
  rw [resample row i]
  calc
    _ ≤ ∑ y, w i y * (2 * K * b * safeMass U S w T) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hn i y)
      calc
        _ ≤ ∑ v ∈ U y, mass (joint w) (fun x => Safe U S T x ∧ Occupied U T v x) := by
          refine mass_cover hW (U y) (fun v x => Safe U S T x ∧ Occupied U T v x) ?_
          rintro x ⟨h, v, hv, hvx⟩
          rw [Function.update_self] at hv
          exact ⟨v, hv, (update_safe U S hi x y).mp h, (update_occupied U hi x y v).mp hvx⟩
        _ ≤ ∑ _v ∈ U y, 2 * b * safeMass U S w T :=
          sum_le_sum fun v _ => conditioned_load U S hn row load ih v
        _ = ((U y).card : ℝ) * (2 * b * safeMass U S w T) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (2 * b * safeMass U S w T) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size y)) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [← sum_mul, row, one_mul]

/-- Adjoining a new index retains at least half the previous safe mass,
provided the same bound holds on deleting each of the old indices. -/
private theorem extend
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (size : ∀ x, (U x).card ≤ K) (hb : 0 ≤ b)
    (hit : ∀ i, mass (w i) (fun x => ¬Disjoint S (U x)) ≤ a)
    (load : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b)
    (budget : a + 2 * K * b ≤ 1 / 2)
    (ih : ∀ j ∈ T, safeMass U S w (T.erase j) ≤ 2 * safeMass U S w T)
    (hi : i ∉ T) :
    safeMass U S w T ≤ 2 * safeMass U S w (insert i T) := by
  let B : (I → Ω) → Prop := fun x => Safe U S T x ∧ ¬Disjoint S (U (x i))
  let C : (I → Ω) → Prop :=
    fun x => Safe U S T x ∧ ∃ v ∈ U (x i), Occupied U T v x
  have hW := joint_nonneg hn
  have hZ : 0 ≤ safeMass U S w T := mass_nonneg hW _
  have hB : mass (joint w) B ≤ a * safeMass U S w T := by
    unfold B
    rw [independent row i (Safe U S T) (fun y => ¬Disjoint S (U y))
      (update_safe U S hi)]
    exact mul_le_mul_of_nonneg_right (hit i) hZ
  have hC : mass (joint w) C ≤ 2 * K * b * safeMass U S w T :=
    collision U S hn row size hb load ih hi
  have hD : safeMass U S w T ≤ safeMass U S w (insert i T) +
      1 / 2 * safeMass U S w T := by
    calc
      _ ≤ safeMass U S w (insert i T) + mass (joint w) (fun x => B x ∨ C x) :=
        mass_union hW (safe_insert_or_hit U S i T)
      _ ≤ safeMass U S w (insert i T) + (mass (joint w) B + mass (joint w) C) :=
        add_le_add_right (mass_union hW (fun _ h => h)) _
      _ ≤ safeMass U S w (insert i T) + (a * safeMass U S w T +
          2 * K * b * safeMass U S w T) := add_le_add_right (add_le_add hB hC) _
      _ ≤ _ := by
        rw [← add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right budget hZ) _
  linarith

/-- The local lemma, with a quantitative bound for each deleted constraint. -/
theorem erase_bound
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (size : ∀ x, (U x).card ≤ K) (hb : 0 ≤ b)
    (hit : ∀ i, mass (w i) (fun x => ¬Disjoint S (U x)) ≤ a)
    (load : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b)
    (budget : a + 2 * K * b ≤ 1 / 2)
    (T : Finset I) : ∀ i ∈ T, safeMass U S w (T.erase i) ≤ 2 * safeMass U S w T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro i hi
    have h := extend U S hn row size hb hit load budget
      (ih (T.erase i) (erase_ssubset hi)) (notMem_erase i T)
    rwa [insert_erase hi] at h

theorem safeMass_pos
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (size : ∀ x, (U x).card ≤ K) (hb : 0 ≤ b)
    (hit : ∀ i, mass (w i) (fun x => ¬Disjoint S (U x)) ≤ a)
    (load : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b)
    (budget : a + 2 * K * b ≤ 1 / 2)
    (T : Finset I) : 0 < safeMass U S w T := by
  induction T using Finset.induction_on with
  | empty =>
    simp [safeMass, mass, Safe, joint_one row]
  | @insert i T hi ih =>
    have h := erase_bound U S hn row size hb hit load budget
      (insert i T) i (mem_insert_self i T)
    rw [erase_insert hi] at h
    linarith

omit [DecidableEq I] in
/-- Choose one positive-weight option at each index. The options avoid the
forbidden set and have disjoint supports. Here `a` controls the probability
of hitting the forbidden set at one index, and `b` controls the expected
total number of choices marking any fixed vertex. -/
theorem disjoint_choice [DecidableEq V] (w : I → Ω → ℝ) (U : Ω → Finset V)
    (S : Finset V) {a b : ℝ} {K : ℕ}
    (hn : ∀ i x, 0 ≤ w i x) (row : ∀ i, ∑ x, w i x = 1)
    (size : ∀ x, (U x).card ≤ K) (hb : 0 ≤ b)
    (hit : ∀ i, (∑ x, if ¬Disjoint S (U x) then w i x else 0) ≤ a)
    (load : ∀ v, (∑ i, ∑ x, if v ∈ U x then w i x else 0) ≤ b)
    (budget : a + 2 * K * b ≤ 1 / 2) :
    ∃ x : I → Ω, (∀ i, 0 < w i (x i)) ∧ (∀ i, Disjoint S (U (x i))) ∧
      ∀ i j, i ≠ j → Disjoint (U (x i)) (U (x j)) := by
  classical
  have h₁ : ∀ i, mass (w i) (fun x => ¬Disjoint S (U x)) ≤ a := by
    intro i
    rw [mass_eq]
    exact hit i
  have h₂ : ∀ v, ∑ i, mass (w i) (fun x => v ∈ U x) ≤ b := by
    intro v
    refine le_trans (sum_le_sum fun i _ => ?_) (load v)
    exact (mass_eq (w i) (fun x => v ∈ U x)).le
  obtain ⟨x, hx, h⟩ := exists_of_mass_pos (safeMass_pos U S hn row size hb h₁ h₂ budget univ)
  exact ⟨x, joint_pos_at hn hx, fun i => h.1 i (mem_univ i),
    fun i j => h.2 i (mem_univ i) j (mem_univ j)⟩

end
end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Disjoint paths from finite connection laws

The forbidden-set and load estimates leave enough room in the local lemma
for all `t ≥ 128`. For a choice of positive mass, the paths furnished by the
laws have their interiors contained in the selected supports.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

/-- The numerical condition for the two half-walks of a connection. -/
theorem route_budget {t : ℕ} (ht : 128 ≤ t) :
    4 * ((t : ℝ) + 1) * (16 / (t : ℝ)^4) +
      2 * ((2 * (t + 1) : ℕ) : ℝ) *
        (32 * ((t : ℝ) + 1) * (16 / (t : ℝ)^4)) ≤ 1 / 2 := by
  have h : (128 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  have h₂ : (128 : ℝ)^2 ≤ (t : ℝ)^2 := by gcongr
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (t : ℝ))
  push_cast
  field_simp
  nlinarith

variable {I V : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {S : Finset V} {a b : I → V} {t : ℕ}

/-- Apply the local lemma without additional assumptions on the graph.
Everything needed about the walk law is contained in `Mix.Routes`. -/
theorem of_routes (ht : 128 ≤ t) (R : Mix.Routes G S a b t (16 / (t : ℝ)^4)) :
    ∃ p : ∀ i, G.Walk (a i) (b i),
      (∀ i, (p i).IsPath) ∧
      (∀ i, 2 ≤ (p i).length) ∧
      (∀ i, Disjoint ((p i).support.toFinset \ {a i, b i}) S) ∧
      (∀ i j, i ≠ j → Disjoint ((p i).support.toFinset \ {a i, b i})
        ((p j).support.toFinset \ {a j, b j})) := by
  have hb : 0 ≤ 32 * ((t : ℝ) + 1) * (16 / (t : ℝ)^4) := by positivity
  obtain ⟨x, hx, hS, hd⟩ :=
    disjoint_choice R.w R.support S R.nonneg R.row R.size hb R.bad R.load (route_budget ht)
  choose p path len sub using fun i => R.path i (x i) (hx i) (hS i)
  exact ⟨p, path, len, fun i => (hS i).symm.mono_left (sub i),
    fun i j hij => (hd i j hij).mono (sub i) (sub j)⟩

/-- A distribution for each admissible family of pairs suffices to route all
such families. The set of indices and the graph may be empty. -/
theorem routable_of_routes [DecidableEq I] (ht : 128 ≤ t)
    (law : ∀ a b : I → V, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      (∀ i, a i ≠ b i) → (∀ v, (univ.filter fun i => a i = v).card +
        (univ.filter fun i => b i = v).card ≤ 2) →
      Nonempty (Mix.Routes G S a b t (16 / (t : ℝ)^4))) :
    Routable G S I := by
  intro a b aS bS dist mult
  obtain ⟨R⟩ := law a b aS bS dist mult
  exact of_routes ht R

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Turning two lazy half-walks into one simple connection

We truncate each half at a common vertex, suppressing stationary steps.
The resulting walk does not use the direct edge between its endpoints.
This remains true when bypassing repeated vertices, so the resulting path
has length at least two.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset SimpleGraph

variable {V : Type*}

private theorem walk_to_member {G : SimpleGraph V} {a z : V} {r : List V}
    (h : (a :: r).IsChain (fun x y => x = y ∨ G.Adj x y)) (hz : z ∈ a :: r) :
    ∃ w : G.Walk a z, w.support ⊆ a :: r := by
  induction r generalizing a with
  | nil =>
    have he := List.mem_singleton.mp hz
    subst z
    exact ⟨.nil, fun _ hx => hx⟩
  | cons b r ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.nil, by simp⟩
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨w, hw⟩ := ih htail hz
    rcases hab with rfl | hab
    · exact ⟨w, fun _ hx => List.mem_cons_of_mem _ (hw hx)⟩
    · exact ⟨.cons hab w, List.cons_subset_cons _ hw⟩

private theorem two_le_length {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hne : a ≠ b) (he : s(a, b) ∉ w.edges) : 2 ≤ w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons h w =>
    cases w with
    | nil => exact (he (by simp)).elim
    | cons h' w => simp

/-- Joining two meeting half-walks and erasing loops gives the required
simple path, even when the two original terminals are adjacent. -/
theorem path_of_halves [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (a b : V) (r s : List V) (ha : a ∈ S) (hb : b ∈ S) (dist : a ≠ b)
    (hr : (a :: r).IsChain (fun x y => x = y ∨ G.Adj x y))
    (hs : (b :: s).IsChain (fun x y => x = y ∨ G.Adj x y))
    (meet : ∃ z, z ∈ r ∧ z ∈ s) (clear : Disjoint S (r.toFinset ∪ s.toFinset)) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      (p.support.toFinset \ {a, b}) ⊆ (r.toFinset ∪ s.toFinset) := by
  obtain ⟨z, zr, zs⟩ := meet
  obtain ⟨p, hp⟩ := walk_to_member hr (List.mem_cons_of_mem a zr)
  obtain ⟨q, hq⟩ := walk_to_member hs (List.mem_cons_of_mem b zs)
  let w := p.append q.reverse
  have he : s(a, b) ∉ w.edges := by
    intro h
    rw [show w = p.append q.reverse from rfl, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at h
    rcases h with h | h
    · have hx := (List.mem_cons.mp (hp (p.snd_mem_support_of_mem_edges h))).resolve_left dist.symm
      exact disjoint_left.mp clear hb (mem_union_left _ (List.mem_toFinset.mpr hx))
    · have hx := (List.mem_cons.mp (hq (q.fst_mem_support_of_mem_edges h))).resolve_left dist
      exact disjoint_left.mp clear ha (mem_union_right _ (List.mem_toFinset.mpr hx))
  refine ⟨w.bypass, w.bypass_isPath, two_le_length _ dist
    (fun h => he (w.edges_bypass_subset_edges h)), ?_⟩
  intro v hv
  obtain ⟨h, hn⟩ := mem_sdiff.mp hv
  have hvw := w.support_bypass_subset_support (List.mem_toFinset.mp h)
  rw [show w = p.append q.reverse from rfl, Walk.mem_support_append_iff,
    Walk.support_reverse, List.mem_reverse] at hvw
  simp only [mem_insert, mem_singleton, not_or] at hn
  rcases hvw with h | h
  · exact mem_union_left _ (List.mem_toFinset.mpr ((List.mem_cons.mp (hp h)).resolve_left hn.1))
  · exact mem_union_right _ (List.mem_toFinset.mpr ((List.mem_cons.mp (hq h)).resolve_left hn.2))

end LargeTransversals.Upper.LocalLemma

end
