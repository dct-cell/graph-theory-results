module

public import LPTLCT.Packing.Cover

@[expose] public section

section

noncomputable section

/-! # Uniform linear control for the cube-root logarithmic curve -/

namespace LargeTransversals.Upper.Poly

open Filter Real

/-- Above the threshold, the curve divided by its argument is decreasing.
The bound is uniform in the larger argument. -/
lemma curve_sublinear {b : ℕ} {x u : ℝ} (hx : 1 < x) (hb : 3 * (b : ℝ) ≤ log x)
    (hu : x ≤ u) : curve b u ≤ (curve b x / x) * u := by
  have x0 : 0 < x := zero_lt_one.trans hx
  have u0 : 0 < u := x0.trans_le hu
  have xl := log_pos hx
  have ul := log_pos (hx.trans_le hu)
  have diff : 0 ≤ log (log u) - log (log x) :=
    sub_nonneg.mpr (log_le_log xl (log_le_log x0 hu))
  have upper : (log (log u) - log (log x)) * log x ≤ log u - log x := by
    have step := log_le_sub_one_of_pos (div_pos ul xl)
    rw [log_div ul.ne' xl.ne'] at step
    exact (mul_le_mul_of_nonneg_right step xl.le).trans_eq
      (by rw [sub_mul, div_mul_cancel₀ _ xl.ne', one_mul])
  have compare := mul_le_mul_of_nonneg_left
    (show (b : ℝ) ≤ 2/3 * log x by linarith) diff
  have cx : 0 < curve b x := mul_pos (rpow_pos_of_pos x0 _) (pow_pos xl _)
  have cu : 0 < curve b u := mul_pos (rpow_pos_of_pos u0 _) (pow_pos ul _)
  rw [← log_le_log_iff cu (mul_pos (div_pos cx x0) u0),
    log_mul (div_pos cx x0).ne' u0.ne', log_div cx.ne' x0.ne']
  unfold curve
  rw [log_mul (rpow_pos_of_pos u0 _).ne' (pow_pos ul _).ne',
    log_mul (rpow_pos_of_pos x0 _).ne' (pow_pos xl _).ne',
    log_rpow u0, log_rpow x0, log_pow, log_pow]
  linarith only [compare,upper]

theorem curve_bound (b N : ℕ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ curve b x ∧ (N : ℝ) ≤ curve b x ∧
    0 ≤ curve b x / x ∧
    (∀ u : ℕ, 1 ≤ u → curve b u ≤ 2 * curve b x + (curve b x / x) * ((u - 1 : ℕ) : ℝ)) ∧
    (3 * curve b x < curve (b+1) x) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 4,
    tendsto_log_atTop.eventually_ge_atTop (3 * (b : ℝ)),
    tendsto_log_atTop.eventually_ge_atTop (3 * (N : ℝ))] with x hx xl hb hN
  have x0 : 0 < x := zero_lt_one.trans hx
  have base : 1 ≤ x ^ (1/3 : ℝ) := one_le_rpow hx.le (by norm_num)
  have factor : 1 ≤ (log x)^b := one_le_pow₀ (by linarith)
  have below : x ^ (1/3 : ℝ) ≤ curve b x :=
    le_mul_of_one_le_right (zero_le_one.trans base) factor
  have pos : 0 < curve b x := zero_lt_one.trans_le (base.trans below)
  have slope := (div_pos pos x0).le
  refine ⟨base.trans below,?_,slope,?_,?_⟩
  · apply le_trans _ below
    rw [rpow_def_of_pos x0]
    exact le_trans (by linarith only [hN] : (N:ℝ) ≤ log x * (1/3:ℝ) + 1)
      (add_one_le_exp _)
  · intro u hu
    have one : (1:ℝ) ≤ u := by exact_mod_cast hu
    rcases le_total (u:ℝ) x with small | big
    · have mono : curve b u ≤ curve b x :=
        mul_le_mul (rpow_le_rpow (by positivity) small (by norm_num))
          (pow_le_pow_left₀ (log_nonneg one) (log_le_log (by positivity) small) b)
          (pow_nonneg (log_nonneg one) _) (by positivity)
      exact mono.trans ((by linarith only [pos] : curve b x ≤ 2*curve b x).trans
        (le_add_of_nonneg_right (mul_nonneg slope (Nat.cast_nonneg _))))
    · apply (curve_sublinear hx hb big).trans
      rw [Nat.cast_sub hu,Nat.cast_one,mul_sub,mul_one]
      have cap : curve b x / x ≤ curve b x := div_le_self pos.le hx.le
      linarith only [cap,pos]
  · have multiple : curve (b+1) x = log x * curve b x := by
      unfold curve
      rw [pow_succ]
      ring
    rw [multiple]
    exact mul_lt_mul_of_pos_right (by linarith) pos

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset Filter SimpleGraph Packing

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : ℝ}

/-- Use the small shore itself below the threshold, and otherwise apply
the estimate to its own vertex type and lift the resulting cover. -/
theorem local_of_curve {d : ℕ} {N : ℕ} (ha : (N:ℝ) ≤ a) (hb : 0 ≤ b)
    (big : ∀ {W : Type} [DecidableEq W] [Fintype W], N ≤ Fintype.card W →
      ∀ (H : SimpleGraph W) (E : Set (Finset W)), Intersecting E →
      (∀ A ∈ E, Deficit H A 0) → (τ E : ℝ) < curve d (Fintype.card W))
    (bound : ∀ t : ℕ, 1 ≤ t → curve d t ≤ a + b * ((t - 1 : ℕ) : ℝ)) : Local G a b := by
  intro U F sub opt inter
  by_cases hi : N ≤ U.card ∧ 1 ≤ U.card
  · let E : Set (Finset U) := Finset.subtype (· ∈ U) '' F
    have meet : Intersecting E := by
      rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩
      obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (inter _ ha _ hb)
      exact not_disjoint_iff.mpr ⟨⟨v,sub _ ha hv⟩,mem_subtype.mpr hv,mem_subtype.mpr hv'⟩
    have best : ∀ X ∈ E, Deficit (G.induce (U : Set V)) X 0 := by
      rintro _ ⟨A,hA,rfl⟩
      exact deficit_induce (opt _ hA) (sub _ hA)
    have est := big (W := ↥U) (by rw [Fintype.card_coe]; exact hi.1) _ E meet best
    rw [Fintype.card_coe] at est
    obtain ⟨S,hit,size,_⟩ := τ_minimum meet.empty_notMem
    refine ⟨S.image Subtype.val,?_,?_⟩
    · intro A hA
      obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp (hits_iff.mp hit _ ⟨A,hA,rfl⟩)
      exact not_disjoint_iff.mpr ⟨_,mem_subtype.mp hx,mem_image_of_mem _ hs⟩
    rw [card_image_of_injective _ Subtype.val_injective, size]
    exact est.le.trans (bound _ hi.2)
  · have small : U.card ≤ N := by omega
    refine ⟨U,?_,(Nat.cast_le.mpr small).trans (ha.trans (le_add_of_nonneg_right
      (mul_nonneg hb (Nat.cast_nonneg _))))⟩
    intro A hA
    obtain ⟨x,hx⟩ := (opt _ hA).nonempty
    exact not_disjoint_iff.mpr ⟨x,hx,sub _ hA hx⟩

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# A polylogarithmic loss in terms of the average order
-/

namespace LargeTransversals.Upper.Poly
open Finset Filter SimpleGraph Packing

def PackingEstimate (b : ℕ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)) (p : ℕ), 0 < p → N*p ≤ Fintype.card V →
      (∀ A ∈ F, Deficit G A 0) → number F ≤ p →
      (τ F:ℝ) < p * curve b ((Fintype.card V:ℝ)/p)

theorem packing_of_estimate {b : ℕ} (up : Estimate b) : PackingEstimate (b+1) := by
  obtain ⟨N,hN⟩ := up
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (curve_bound b N))
  obtain ⟨m,hm⟩ := exists_nat_gt r
  refine ⟨m,?_⟩
  intro V _ _ G F p hp big opt atmost
  let n : ℝ := Fintype.card V
  let x := n / p
  have p0 : (0:ℝ) < p := by exact_mod_cast hp
  have mx : (m:ℝ) ≤ x := (le_div_iff₀ p0).mpr (by unfold n; exact_mod_cast big)
  obtain ⟨x0,pos,cst,ratio,line,large⟩ := hr x (hm.le.trans mx)
  have loc : Local G (2 * curve b x) (curve b x / x) :=
    local_of_curve (by linarith only [cst,pos]) ratio hN line
  have t := transfer loc (by linarith only [pos]) ratio opt
  have sz : (((Fintype.card V - 1 : ℕ) : ℝ)) ≤ n := by unfold n; exact_mod_cast Nat.sub_le _ _
  have add : curve b x / x * n = curve b x * p := by
    calc
      _ = curve b x / x * (x*p) := by rw [show x*(p:ℝ) = n from div_mul_cancel₀ _ p0.ne']
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ x0.ne']
  calc
    (τ F:ℝ) ≤ 2 * curve b x * p + curve b x / x * n :=
      t.trans (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast atmost) (by linarith))
        (mul_le_mul_of_nonneg_left sz ratio))
    _ = p * (3 * curve b x) := by rw [add]; ring
    _ < (p:ℝ) * curve (b+1) x := mul_lt_mul_of_pos_left large p0

theorem estimate_of_packing {b : ℕ} (up : PackingEstimate b) : Estimate b := by
  obtain ⟨N,bound⟩ := up
  refine ⟨N,?_⟩
  intro V _ _ size G F meet opt
  simpa using bound G F 1 (by decide) (by simpa) opt (number_le_one meet)

/-- The price estimate holds with the same positive exponent for both
the intersecting and the general case. -/
theorem general_of_iteration (no : NoArms.{0}) :
    ∃ b : ℕ, 0 < b ∧ Estimate b ∧ PackingEstimate b := by
  obtain ⟨b,cube⟩ := cube_of_iteration no
  have pack := packing_of_estimate (to_curve cube)
  exact ⟨_,Nat.succ_pos b,estimate_of_packing pack,pack⟩

end LargeTransversals.Upper.Poly

end

end
