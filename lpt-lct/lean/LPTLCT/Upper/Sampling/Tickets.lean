module

public import LPTLCT.Upper.Sampling.Bank

@[expose] public section

section

noncomputable section

/-! # Independent tickets on a finite set of gates

A trial picks one old panel and one ticket at each gate. To compute the
marginal at a gate, exchange its value with a fresh ticket. This operation
is a permutation of the augmented sample space. -/

namespace LargeTransversals.Upper.Poly.Ticket
open Finset

section Swap

variable {A B : Type} [DecidableEq A]

private def exchange (u : A) : ((A → B) × B) ≃ ((A → B) × B) where
  toFun p := (Function.update p.1 u p.2, p.1 u)
  invFun p := (Function.update p.1 u p.2, p.1 u)
  left_inv := by
    rintro ⟨f,s⟩
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
  right_inv := by
    rintro ⟨f,s⟩
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self]

variable [Fintype A] [Fintype B]

private theorem exchange_sum (u : A) (value : (A → B) → ℝ) :
    (Fintype.card B : ℝ) * (∑ f, value f) =
      ∑ f : A → B, ∑ s : B, value (Function.update f u s) := by
  have eq := (exchange (B := B) u).sum_comp (fun p => value p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  change (∑ f : A → B, ∑ s : B, value (Function.update f u s)) =
    ∑ f : A → B, ∑ _ : B, value f at eq
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using eq.symm

private theorem unary_sum (u : A) (F : B → ℝ) :
    (Fintype.card B : ℝ) * (∑ f : A → B, F (f u)) =
      (Fintype.card (A → B) : ℝ) * ∑ s, F s := by
  rw [exchange_sum u]
  simp only [Function.update_self, sum_const, card_univ, nsmul_eq_mul]

private theorem binary_sum {u v : A} (hne : u ≠ v) (F : B → B → ℝ) :
    (Fintype.card B : ℝ)^2 * (∑ f : A → B, F (f u) (f v)) =
      (Fintype.card (A → B) : ℝ) * ∑ s, ∑ t, F s t := by
  rw [sq, mul_assoc, exchange_sum u]
  simp only [Function.update_self, Function.update_of_ne hne.symm]
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun s _ => unary_sum v (F s)

end Swap

variable {k : ℕ} {Y : Type} [DecidableEq Y] (U : Finset Y)

/-- A trial contains one panel and independent tickets just on the gates in use. -/
abbrev Sample (k : ℕ) := Index k × (↥U → Index k)

/-- Tests use total ticket functions. Unused gates receive the first ticket. -/
def extend (t : ↥U → Index k) (u : Y) : Index k :=
  if h : u ∈ U then t ⟨u,h⟩ else ⟨0,panels_pos k⟩

@[simp] theorem extend_mem (t : ↥U → Index k) {u : Y} (hu : u ∈ U) :
    extend U t u = t ⟨u,hu⟩ := by simp [extend, hu]

/-- Uniform expectation over the old panel and the tickets. -/
def mean (bad : Index k → (Y → Index k) → Prop) : ℝ :=
  (∑ p : Sample U k, ind (bad p.1 (extend U p.2))) / (Fintype.card (Sample U k) : ℝ)

private theorem card_pos (k : ℕ) : 0 < (Fintype.card (Sample U k) : ℝ) := by
  let z : Index k := ⟨0,panels_pos k⟩
  let : Nonempty (Sample U k) := ⟨z,fun _ => z⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

variable (bad : Index k → (Y → Index k) → Prop)

private theorem normalize (q : ℕ) (N : Index k → ℝ)
    (eq : ∀ w, (Fintype.card (Index k) : ℝ)^q *
      (∑ t : ↥U → Index k, ind (bad w (extend U t))) =
        (Fintype.card (↥U → Index k) : ℝ) * N w) :
    mean U bad = (∑ w, N w) / (panels k : ℝ)^(q+1) := by
  have hp : 0 < (panels k : ℝ) := Nat.cast_pos.mpr (panels_pos k)
  have hc : (Fintype.card (Index k) : ℝ) = (panels k : ℝ) :=
    congrArg Nat.cast (Fintype.card_fin (panels k))
  unfold mean
  rw [div_eq_div_iff (card_pos U k).ne' (pow_pos hp _).ne',
    Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← hc, pow_succ]
  calc
    _ = ((Fintype.card (Index k) : ℝ)^q *
        (∑ w, ∑ t : ↥U → Index k, ind (bad w (extend U t)))) *
          (Fintype.card (Index k) : ℝ) := by ring
    _ = _ := by
      rw [mul_sum, sum_congr rfl (fun w _ => eq w), ← mul_sum]
      ring

/-- A one-gate test only needs the panel and one uniform ticket. -/
theorem unary {u : Y} (hu : u ∈ U) (F : Index k → Index k → Prop)
    (eq : ∀ w t, bad w t ↔ F w (t u)) :
    mean U bad = (∑ w, ∑ s, ind (F w s)) / (panels k : ℝ)^2 := by
  apply normalize U bad 1 (fun w => ∑ s, ind (F w s))
  intro w
  simp only [pow_one, eq, extend_mem U _ hu]
  exact unary_sum (⟨u,hu⟩ : ↥U) (fun s => ind (F w s))

/-- Distinct gates retain the product law even when the old panel is shared. -/
theorem binary {u v : Y} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (F : Index k → Index k → Index k → Prop)
    (eq : ∀ w t, bad w t ↔ F w (t u) (t v)) :
    mean U bad = (∑ w, ∑ s, ∑ t, ind (F w s t)) / (panels k : ℝ)^3 := by
  apply normalize U bad 2 (fun w => ∑ s, ∑ t, ind (F w s t))
  intro w
  have ne : (⟨u,hu⟩ : ↥U) ≠ ⟨v,hv⟩ := fun h => hne (congrArg Subtype.val h)
  simp only [eq, extend_mem U _ hu, extend_mem U _ hv]
  exact binary_sum ne (fun s t => ind (F w s t))

/-- For every nonnegative weighting of the tests, some trial is no worse
than the proposed bounds in weighted sum. -/
private theorem feasible {X : Type} (T : Finset X)
    (test : Index k → (Y → Index k) → X → Prop) (limit : X → ℝ)
    (avg : ∀ x ∈ T, mean U (fun w t => test w t x) ≤ limit x)
    (weight : X → ℝ) (hw : ∀ x ∈ T, 0 ≤ weight x) :
    ∃ p : Sample U k, (∑ x ∈ T, weight x * ind (test p.1 (extend U p.2) x)) ≤
      ∑ x ∈ T, weight x * limit x := by
  let B (p : Sample U k) (x : X) := test p.1 (extend U p.2) x
  have bound (x : X) (hx : x ∈ T) :
      (∑ p, ind (B p x)) ≤ limit x * (Fintype.card (Sample U k) : ℝ) :=
    (div_le_iff₀ (card_pos U k)).mp (avg x hx)
  have total : (∑ p, ∑ x ∈ T, weight x * ind (B p x)) ≤
      ∑ _ : Sample U k, ∑ x ∈ T, weight x * limit x := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    apply sum_le_sum
    intro x hx
    rw [← mul_sum]
    calc
      _ ≤ weight x * (limit x * Fintype.card (Sample U k)) :=
        mul_le_mul_of_nonneg_left (bound x hx) (hw x hx)
      _ = _ := by ring
  let z : Index k := ⟨0,panels_pos k⟩
  have ne : (univ : Finset (Sample U k)).Nonempty := ⟨(z,fun _ => z), mem_univ _⟩
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le ne total
  exact ⟨p,hp⟩

/-- Simultaneously realize the mean bounds to within one panel tolerance. -/
theorem select_of_sparsify (thin : Sparsify) {X : Type} [DecidableEq X]
    (hk : 10 ≤ Search.logK k) (U : Finset Y) (T : Finset X) (card : T.card ≤ k^12)
    (bad : Index k → (Y → Index k) → X → Prop) (limit : X → ℝ)
    (avg : ∀ x ∈ T, mean U (fun w t => bad w t x) ≤ limit x) :
    ∃ (π : Index k → Index k) (f : Index k → Y → Index k), ∀ x ∈ T,
      (Atlas.errors k (fun s => bad (π s) (f s) x) : ℝ) ≤
        (panels k : ℝ) * (limit x + Atlas.tol k) := by
  have nonneg (x : X) (hx : x ∈ T) : 0 ≤ limit x := by
    refine le_trans ?_ (avg x hx)
    exact div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (card_pos U k).le
  let B (p : Sample U k) (x : X) := bad p.1 (extend U p.2) x
  have oracle : ∀ w : X → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ p, True ∧ (∑ x ∈ T, w x * ind (B p x)) ≤ ∑ x ∈ T, w x * limit x := by
    intro w hw
    obtain ⟨p,hp⟩ := feasible U T bad limit avg w hw
    exact ⟨p,trivial,hp⟩
  obtain ⟨seq,_,bound⟩ := thin hk T card (fun _ => True) B limit nonneg oracle
  exact ⟨fun s => (seq s).1, fun s => extend U (seq s).2, bound⟩

end LargeTransversals.Upper.Poly.Ticket

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Ticket

/-- Choose one old panel and one ticket function for each new panel.
All tests obey their individual bounds, up to a single tolerance. -/
theorem select {k : ℕ} {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (hk : 10 ≤ Search.logK k) (U : Finset Y) (T : Finset X) (card : T.card ≤ k^12)
    (bad : Index k → (Y → Index k) → X → Prop) (limit : X → ℝ)
    (avg : ∀ x ∈ T, mean U (fun w t => bad w t x) ≤ limit x) :
    ∃ (π : Index k → Index k) (f : Index k → Y → Index k), ∀ x ∈ T,
      (Atlas.errors k (fun s => bad (π s) (f s) x) : ℝ) ≤
        (panels k : ℝ) * (limit x + Atlas.tol k) :=
  select_of_sparsify sparsify hk U T card bad limit avg

end LargeTransversals.Upper.Poly.Ticket

end

end

section

noncomputable section

/-! # One common resampling for the next atlas

Point coverage, single-chain activity and compatibility of distinct gates
are tested together. Any atlas realizing the selected chains on the given
gates inherits the three bounds, regardless of its group names. -/

namespace LargeTransversals.Upper.Poly.Ticket
open Finset

variable {k j N : ℕ} {A : Atlas k j} {Y : Finset ℕ}
    {d : Index k → ℕ → Index k → Draw}

private abbrev Test := (ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × ℕ)

private def tests (Y : Finset ℕ) (N : ℕ) : Finset Test :=
  (Y ×ˢ Iic N).disjSum (Y.disjSum Y.offDiag)

private theorem tests_small (hk : 10 ≤ Search.logK k) (hN : N ≤ k^3) (hY : Y.card ≤ k^3) :
    (tests Y N).card ≤ k^12 := by
  have big : 2 ≤ k := by
    unfold Search.logK at hk
    have := Nat.log_le_self 2 k
    omega
  have low : 1 ≤ k^3 := le_trans (by decide : 1 ≤ 2^3) (Nat.pow_le_pow_left big _)
  have six : 4 ≤ k^6 := le_trans (by decide : 4 ≤ 2^6) (Nat.pow_le_pow_left big _)
  rw [tests, card_disjSum, card_disjSum, card_product, Nat.card_Iic, offDiag_card]
  calc
    _ ≤ k^3 * (k^3+1) + (k^3 + k^3*k^3) :=
      Nat.add_le_add (Nat.mul_le_mul hY (Nat.add_le_add_right hN _))
        (Nat.add_le_add hY ((Nat.sub_le _ _).trans (Nat.mul_le_mul hY hY)))
    _ ≤ 4*k^6 := by nlinarith only [Nat.mul_le_mul_right (k^3) low]
    _ ≤ k^6*k^6 := Nat.mul_le_mul_right _ six
    _ = k^12 := (pow_add k 6 6).symm

private def bad (A : Atlas k j) (d : Index k → ℕ → Index k → Draw)
    (w : Index k) (t : ℕ → Index k) : Test → Prop
  | .inl (y,p) => Chain.Covers ((d w y (t y)).chain (A w)) p
  | .inr (.inl y) => ¬Chain.Active ((d w y (t y)).chain (A w))
  | .inr (.inr (y,z)) => ¬Chain.Good ((d w y (t y)).chain (A w))
      ((d w z (t z)).chain (A w))

private def limit (k j : ℕ) : Test → ℝ
  | .inl _ => Atlas.pointFee k (j+1) - Atlas.tol k
  | .inr _ => Atlas.pairFee k (j+1) - Atlas.tol k

private theorem test_mean (bounds : Bank.Bounds A Y N d) :
    ∀ x ∈ tests Y N, mean Y (fun w t => bad A d w t x) ≤ limit k j x := by
  rintro (⟨y,p⟩ | y | ⟨y,z⟩) hx
  · obtain ⟨hy,hp⟩ := mem_product.mp (inl_mem_disjSum.mp hx)
    exact (unary Y (fun w t => bad A d w t (.inl (y,p))) hy
      (fun w s => Chain.Covers ((d w y s).chain (A w)) p)
      (fun _ _ => Iff.rfl)).trans_le (bounds.point y hy p (mem_Iic.mp hp))
  · have hy := inl_mem_disjSum.mp (inr_mem_disjSum.mp hx)
    exact (unary Y (fun w t => bad A d w t (.inr (.inl y))) hy
      (fun w s => ¬Chain.Active ((d w y s).chain (A w)))
      (fun _ _ => Iff.rfl)).trans_le (bounds.single y hy)
  · obtain ⟨hy,hz,ne⟩ := mem_offDiag.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp hx))
    exact (binary Y (fun w t => bad A d w t (.inr (.inr (y,z)))) hy hz ne
      (fun w s t => ¬Chain.Good ((d w y s).chain (A w)) ((d w z t).chain (A w)))
      (fun _ _ => Iff.rfl)).trans_le (bounds.pair y hy z hz ne)

/-- The gates can draw new tickets simultaneously for all three kinds of tests. -/
theorem renew (hk : 10 ≤ Search.logK k) (hN : N ≤ k^3) (hY : Y.card ≤ k^3)
    (bounds : Bank.Bounds A Y N d) :
    ∃ (π : Index k → Index k) (f : Index k → ℕ → Index k),
      ∀ new : Atlas k (j+1),
        (∀ w, ∀ y ∈ Y, (new w).zone ((new w).group y) =
          (d (π w) y (f w y)).chain (A (π w))) → Atlas.Regular new Y N := by
  obtain ⟨π,f,cert⟩ := select hk Y (tests Y N) (tests_small hk hN hY)
    (bad A d) (limit k j) (test_mean bounds)
  refine ⟨π,f,?_⟩
  intro new zone
  refine ⟨?_,?_,?_⟩
  · intro y hy p hp
    have h := cert (.inl (y,p))
      (inl_mem_disjSum.mpr (mem_product.mpr ⟨hy,mem_Iic.mpr hp⟩))
    change (Atlas.errors k (fun w => Chain.Covers ((new w).zone ((new w).group y)) p) : ℝ) ≤ _
    simp_rw [zone _ y hy]
    simpa only [bad,limit,sub_add_cancel] using h
  · intro y hy
    have h := cert (.inr (.inl y)) (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy))
    change (Atlas.errors k (fun w => ¬Chain.Active ((new w).zone ((new w).group y))) : ℝ) ≤ _
    simp_rw [zone _ y hy]
    simpa only [bad,limit,sub_add_cancel] using h
  · intro y hy z hz ne
    have h := cert (.inr (.inr (y,z))) (inr_mem_disjSum.mpr
      (inr_mem_disjSum.mpr (mem_offDiag.mpr ⟨hy,hz,ne⟩)))
    change (Atlas.errors k (fun w => ¬Chain.Good ((new w).zone ((new w).group y))
      ((new w).zone ((new w).group z))) : ℝ) ≤ _
    simp_rw [zone _ y hy, zone _ z hz]
    simpa only [bad,limit,sub_add_cancel] using h

end LargeTransversals.Upper.Poly.Ticket

end

end
