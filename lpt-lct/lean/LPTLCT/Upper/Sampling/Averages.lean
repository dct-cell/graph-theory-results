module

public import LPTLCT.Upper.Parallel.Panels

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset

/-- The real indicator of one exceptional event. -/
def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp] theorem ind_of_pos {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_of_neg {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> simp

/-- Deterministic sparsification for a finite family of tests, using
one weighted feasibility oracle and a prescribed number of panels. -/
def Sparsify : Prop :=
  ∀ {k : ℕ}, 10 ≤ Search.logK k → ∀ {X Y : Type} [DecidableEq X] (T : Finset X),
    T.card ≤ k^12 → ∀ (ok : Y → Prop) (bad : Y → X → Prop) (limit : X → ℝ),
    (∀ x ∈ T, 0 ≤ limit x) →
    (∀ w : X → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ y, ok y ∧ (∑ x ∈ T, w x * ind (bad y x)) ≤ ∑ x ∈ T, w x * limit x) →
    ∃ seq : Index k → Y, (∀ s, ok (seq s)) ∧
      ∀ x ∈ T, (Atlas.errors k (fun s => bad (seq s) x) : ℝ) ≤
        (panels k : ℝ) * (limit x + Atlas.tol k)

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Weights
open Finset
open scoped Classical

variable {X Y : Type} {t : ℕ}

/-- Number of failures of one test in a sequence of choices. -/
def hits (bad : Y → X → Prop) (seq : Fin t → Y) (x : X) : ℕ := by
  classical
  exact (univ.filter fun s => bad (seq s) x).card

theorem hits_le (bad : Y → X → Prop) (seq : Fin t → Y) (x : X) :
    hits bad seq x ≤ t := by
  classical
  unfold hits
  exact (card_filter_le _ _).trans (by simp)

private theorem hits_cons (bad : Y → X → Prop) (seq : Fin t → Y) (y : Y) (x : X) :
    hits bad (Fin.cons (α := fun _ => Y) y seq) x = hits bad seq x + (if bad y x then 1 else 0) := by
  classical
  simp only [hits, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

/-- A feasibility oracle gives a sequence whose total normalized
weight does not exceed its initial value. The oracle weights divide
by one extra factor, so its one-sided inequality telescopes exactly. -/
theorem choose (T : Finset X) (ok : Y → Prop) (bad : Y → X → Prop) (limit : X → ℝ)
    (nonneg : ∀ x ∈ T, 0 ≤ limit x)
    (supply : ∀ w : X → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ y, ok y ∧ (∑ x ∈ T, w x * ind (bad y x)) ≤ ∑ x ∈ T, w x * limit x)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ seq : Fin n → Y, (∀ s, ok (seq s)) ∧
      (∑ x ∈ T, (1+δ)^(hits bad seq x) / (1+δ * limit x)^n) ≤ (T.card : ℝ) := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun s => Fin.elim0 s, ?_⟩
    simp [hits]
  | succ n ih =>
    obtain ⟨seq, valid, cost⟩ := ih
    let w (x : X) := (1+δ)^(hits bad seq x) / (1+δ * limit x)^(n+1)
    have wpos : ∀ x ∈ T, 0 ≤ w x := by
      intro x hx
      have := nonneg x hx
      unfold w
      positivity
    obtain ⟨y, hy, hcost⟩ := supply w wpos
    refine ⟨Fin.cons (α := fun _ => Y) y seq, ?_, ?_⟩
    · intro s
      cases s using Fin.cases with
      | zero => simpa using hy
      | succ r => simpa using valid r
    calc
      _ = ∑ x ∈ T, (w x + δ * (w x * ind (bad y x))) := by
        apply sum_congr rfl
        intro x _
        rw [hits_cons, pow_add]
        by_cases h : bad y x <;> simp [h, w]
        ring
      _ ≤ ∑ x ∈ T, (w x + δ * (w x * limit x)) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hδ.le)
      _ = ∑ x ∈ T, (1+δ)^(hits bad seq x) / (1+δ * limit x)^n := by
        apply sum_congr rfl
        intro x hx
        have hx' := nonneg x hx
        have hp : 0 < 1 + δ * limit x := by positivity
        rw [show w x + δ * (w x * limit x) = w x * (1 + δ * limit x) by ring]
        unfold w
        rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne']
      _ ≤ _ := cost

end LargeTransversals.Upper.Poly.Weights

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Weights

private theorem power_room {L : ℝ} (hl : 10 ≤ L) :
    12 * L ≤ L^40 * ((L^8)⁻¹ / 2)^2 := by
  have hpos : 0 < L := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hl 2
  have h3 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num : 3 ≤ 24)
  calc
    _ ≤ L^24 / 4 := by nlinarith only [h3, hpos, mul_le_mul_of_nonneg_right h2 hpos.le]
    _ = _ := by field_simp; ring

/-- The panel count more than pays for the logarithm of the number
of tests at learning rate half the requested tolerance. -/
theorem budget {k t : ℕ} (hk : 10 ≤ Search.logK k) (small : t ≤ k^12) (ht : 0 < t) :
    Real.log (t : ℝ) ≤ (panels k : ℝ) * (Atlas.tol k / 2)^2 := by
  have hbase : k ≤ 2^(Search.logK k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have bound : (t : ℝ) ≤ ((2 : ℝ)^(Search.logK k))^12 := by
    exact_mod_cast small.trans (Nat.pow_le_pow_left hbase 12)
  have hlog := Real.log_le_log (by positivity) bound
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [panels_eq, Nat.cast_pow, Atlas.tol]
  apply le_trans _ (power_room (L := (Search.logK k : ℝ)) (by exact_mod_cast hk))
  linarith only [hlog, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Search.logK k))]

/-- Convert one term of the potential into a bound on the hit count.
No upper bound on the oracle's individual limits is required. -/
theorem bound {t n m : ℕ} {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hm : m ≤ n)
    (room : Real.log (t : ℝ) ≤ (n : ℝ) * δ^2)
    (cost : (1+δ)^m / (1+δ*a)^n ≤ (t : ℝ)) :
    (m : ℝ) ≤ (n : ℝ) * (a + 2 * δ) := by
  have hlog := Real.log_le_log (by positivity) cost
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have lo : δ - δ^2 ≤ Real.log (1+δ) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    have hi : (1+δ)⁻¹ ≤ 1 - δ + δ^2 := by
      apply (inv_le_iff_one_le_mul₀ (by positivity)).2
      nlinarith only [show 0 ≤ δ^3 by positivity]
    linarith
  have hi : Real.log (1+δ*a) ≤ δ*a := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+δ*a by positivity)]
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hlog, room, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hmn (sq_nonneg δ)]

end LargeTransversals.Upper.Poly.Weights

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset

/-- Select a common sequence of feasible choices controlling the
frequency of every test up to the prescribed additive tolerance. -/
theorem sparsify {k : ℕ} (hk : 10 ≤ Search.logK k)
    {X Y : Type} [DecidableEq X] (T : Finset X) (small : T.card ≤ k^12)
    (ok : Y → Prop) (bad : Y → X → Prop) (limit : X → ℝ)
    (nonneg : ∀ x ∈ T, 0 ≤ limit x)
    (supply : ∀ w : X → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ y, ok y ∧ (∑ x ∈ T, w x * ind (bad y x)) ≤ ∑ x ∈ T, w x * limit x) :
    ∃ seq : Index k → Y, (∀ s, ok (seq s)) ∧
      ∀ x ∈ T, (Atlas.errors k (fun s => bad (seq s) x) : ℝ) ≤
        (panels k : ℝ) * (limit x + Atlas.tol k) := by
  let δ := Atlas.tol k / 2
  have hδ : 0 < δ := by
    have : 0 < Search.logK k := by omega
    unfold δ Atlas.tol
    positivity
  obtain ⟨seq, valid, cost⟩ := Weights.choose T ok bad limit nonneg supply δ hδ (panels k)
  refine ⟨seq, valid, ?_⟩
  intro x hx
  have room := Weights.budget hk small (card_pos.mpr ⟨x, hx⟩)
  have one : (1+δ)^(Weights.hits bad seq x) / (1+δ * limit x)^(panels k) ≤ (T.card : ℝ) := by
    refine le_trans (single_le_sum (f := fun z =>
      (1+δ)^(Weights.hits bad seq z) / (1+δ * limit z)^(panels k)) ?_ hx) cost
    intro z hz
    have := nonneg z hz
    positivity
  have h := Weights.bound hδ (nonneg x hx) (Weights.hits_le bad seq x) room one
  rw [show 2 * δ = Atlas.tol k by unfold δ; ring] at h
  exact h

end LargeTransversals.Upper.Poly

end

end
