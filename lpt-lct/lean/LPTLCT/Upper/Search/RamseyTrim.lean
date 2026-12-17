module

public import LPTLCT.Upper.Physical.SamplePlan
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

section

/-!
# Ordered finite Ramsey extraction

An ordered pair is queried only in increasing order. A sequence on which
the color of a pair depends just on its first element is obtained by
iteratively retaining a largest color class above the minimum.
-/

namespace LargeTransversals.Upper.Search.Ramsey

open Finset

variable {C : Type*} [Fintype C] {α : Type*} [LinearOrder α]

/-- A sufficient number of indices to retain `n` homogeneous ones. -/
def R (C : Type*) [Fintype C] (n : ℕ) : ℕ :=
  (Fintype.card C + 1) ^ (Fintype.card C * n)

theorem R_pos (C : Type*) [Fintype C] (n : ℕ) : 0 < R C n :=
  Nat.pow_pos (Nat.succ_pos _)

theorem R_mono (C : Type*) [Fintype C] : Monotone (R C) :=
  fun _ _ h => Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ h)

theorem mono {D : Type*} [Fintype D] {n m : ℕ}
    (h : Fintype.card C ≤ Fintype.card D) (h' : n ≤ m) : R C n ≤ R D m :=
  le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h h'))

private theorem fan (f : α → α → C) (m : ℕ) (S : Finset α)
    (h : (Fintype.card C + 1) ^ m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∃ c : α → C, ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = c x := by
  classical
  induction m generalizing S with
  | zero =>
    exact ⟨∅, empty_subset _, card_empty, fun x => f x x, by simp⟩
  | succ m ih =>
    have hs : S.Nonempty := card_pos.mp ((Nat.pow_pos (Nat.succ_pos _)).trans_le h)
    let a := S.min' hs
    have ha : a ∈ S := min'_mem _ _
    have hsize : (univ : Finset C).card * (Fintype.card C + 1) ^ m ≤
        (S.erase a).card := by
      rw [card_univ, card_erase_of_mem ha]
      rw [pow_succ', Nat.add_mul, Nat.one_mul] at h
      have : 0 < (Fintype.card C + 1)^m := Nat.pow_pos (Nat.succ_pos _)
      omega
    obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := f a) (fun _ _ => mem_univ _) ⟨f a a, mem_univ _⟩ hsize
    obtain ⟨T, ht, hcard, c, hc⟩ := ih _ hb
    have hta : a ∉ T := fun ha' => (mem_erase.mp (mem_filter.mp (ht ha')).1).1 rfl
    have hts : T ⊆ S := fun _ hx => (mem_erase.mp (mem_filter.mp (ht hx)).1).2
    refine ⟨insert a T, insert_subset ha hts, by rw [card_insert_of_notMem hta, hcard],
      (fun x => if x = a then b else c x), ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx
    · have hy' := (mem_insert.mp hy).resolve_left hxy.ne'
      simpa using (mem_filter.mp (ht hy')).2
    · have hxa : x ≠ a := ne_of_mem_of_not_mem hx hta
      have hya : y ≠ a := (lt_of_le_of_lt (min'_le S _ (hts hx)) hxy).ne'
      simpa [hxa] using hc _ hx _ ((mem_insert.mp hy).resolve_left hya) hxy

/-- Extract from a finite ordered set, enumerating the result in increasing order. -/
theorem homogeneous_finset {n : ℕ} {S : Finset α} (h : R C n ≤ S.card)
    (f : α → α → C) :
    ∃ (s : Fin n → α) (c : C), StrictMono s ∧ (∀ i, s i ∈ S) ∧
      ∀ i j, i < j → f (s i) (s j) = c := by
  classical
  obtain ⟨T, ht, hcard, g, hg⟩ := fan f (Fintype.card C * n) S h
  obtain ⟨a, _⟩ := card_pos.mp ((R_pos C n).trans_le h)
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (n := n) (f := g) (fun _ _ => mem_univ _) ⟨f a a, mem_univ _⟩
    (by rw [card_univ, hcard])
  let U := T.filter (fun x => g x = b)
  let s : Fin n → α := fun i => U.orderEmbOfFin rfl (i.castLE hb)
  have hu (i) : s i ∈ T ∧ g (s i) = b := mem_filter.mp (U.orderEmbOfFin_mem rfl _)
  have sm : StrictMono s := fun _ _ hij => (U.orderEmbOfFin rfl).strictMono hij
  exact ⟨s, b, sm, fun i => ht (hu i).1,
    fun i j hij => (hg _ (hu i).1 _ (hu j).1 (sm hij)).trans (hu i).2⟩

/-- The ordered pair theorem for a finite index interval. -/
theorem homogeneous {n N : ℕ} (h : R C n ≤ N) (f : Fin N → Fin N → C) :
    ∃ (s : Fin n → Fin N) (c : C), StrictMono s ∧ ∀ i j, i < j → f (s i) (s j) = c := by
  obtain ⟨s, c, sm, _, same⟩ := homogeneous_finset (S := univ)
    (show R C n ≤ (univ : Finset (Fin N)).card by simpa using h) f
  exact ⟨s, c, sm, same⟩

/-- Number of slots needed for the comparison argument in rail substitution. -/
def matrixBound (r : ℕ) : ℕ := R (Fin r → Fin r → Bool) r

theorem matrixBound_pos (r : ℕ) : 0 < matrixBound r := R_pos _ _

theorem matrixBound_mono : Monotone matrixBound := by
  intro r t h
  apply mono (C := Fin r → Fin r → Bool) (D := Fin t → Fin t → Bool) _ h
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) _)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h)

/-- All comparisons between labels at different slots are independent of the
choice of slots, subject to the order of those slots. -/
theorem matrix {r N : ℕ} (h : matrixBound r ≤ N) (x : Fin N → Fin r → α) :
    ∃ s : Fin r → Fin N, StrictMono s ∧ ∀ i j a b, i < j → a < b →
      ∀ u v, (x (s i) u < x (s j) v ↔ x (s a) u < x (s b) v) := by
  obtain ⟨s, _, sm, same⟩ := homogeneous (C := Fin r → Fin r → Bool) (n := r) h
    (fun i j u v => decide (x i u < x j v))
  refine ⟨s, sm, ?_⟩
  intro i j a b hij hab u v
  have he := congrFun (congrFun ((same i j hij).trans (same a b hab).symm) u) v
  simpa using he

end LargeTransversals.Upper.Search.Ramsey

end

section

/-!
# Uniform parameter choices for the ordered parent classes

For fixed arity `r`, the radix is a small positive power of the ambient
parameter `k`. Its tree has constant height. All bounds are uniform in
the size of the track and the exponent of the gate count.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Filter

/-- An arbitrary fixed cost is absorbed by any fixed positive power. -/
theorem eventually_power {δ : ℝ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c ≤ (k : ℝ)^δ :=
  tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop c))

/-- A uniform bound for the number of binary levels. -/
theorem eventually_log {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k^3 →
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^δ := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have small := (isLittleO_log_rpow_atTop hd).def
    (show 0 < log 2 / 12 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_power hd 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually small] with k h1 h4 low n hn
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hp : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
  change ‖log (k : ℝ)‖ ≤ log 2 / 12 * ‖(k : ℝ)^δ‖ at low
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hk),
    abs_of_nonneg (rpow_pos_of_pos hp _).le] at low
  by_cases h : n = 0
  · subst n
    simpa using (show 1 ≤ (k : ℝ)^δ by linarith)
  have size : (2 : ℝ)^(Nat.log 2 n) ≤ (k : ℝ)^3 := by
    exact_mod_cast (Nat.pow_log_le_self 2 h).trans hn
  have hh := log_le_log (by positivity : (0 : ℝ) < 2^(Nat.log 2 n)) size
  rw [log_pow, log_pow] at hh
  rw [Nat.cast_add_one]
  apply le_of_mul_le_mul_right _ l2
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_right h4 l2.le]

/-- A one-factor margin for rounding the larger power down. -/
theorem rpow_le_floor {x δ u v : ℝ} (hx : 1 ≤ x) (hd : 2 ≤ x^δ)
    (hu : 0 ≤ u) (huv : u + δ ≤ v) : x^u ≤ (⌊x^v⌋₊ : ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have h1 := one_le_rpow hx hu
  have h2 := rpow_le_rpow_of_exponent_le hx huv
  rw [rpow_add hp] at h2
  linarith [mul_le_mul_of_nonneg_left hd (rpow_pos_of_pos hp u).le,
    Nat.lt_floor_add_one (x^v)]

/-- Cost of rounding and all tree levels, specialized to a fixed height. -/
structure Scale (k r H B : ℕ) (η : ℝ) : Prop where
  large : 1 < (k : ℝ)
  height : 0 < H
  radix : 0 < B
  arity : 0 < r
  small : 0 < η
  tiny : η ≤ 1 / 10^8
  width : k^3 < B^H
  log : ∀ n : ℕ, n ≤ k^3 → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^(η/100000)
  tree : (((r+1)^H : ℕ) : ℝ) ≤ (k : ℝ)^(η/100000)
  height_le : (H : ℝ) ≤ (k : ℝ)^(η/100000)
  radix_le : (B : ℝ) ≤ (k : ℝ)^(η/100000)
  list_le : (B : ℝ)^r ≤ (k : ℝ)^(η/100000)
  two : 2 ≤ (k : ℝ)^(η/100000)

/-- Height depends on arity and the slack, never on the gate degree. -/
theorem eventually_scale {η : ℝ} (hη : 0 < η) (hs : η ≤ 1 / 10^8)
    {r : ℕ} (hr : 0 < r) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ B : ℕ, Scale k r H B η := by
  let u := η/100000
  let t := u / (r : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : 0 < t := div_pos hu hp
  have ht' : t * r = u := div_mul_cancel₀ _ hp.ne'
  have htu : t ≤ u := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (le_mul_of_one_le_right ht.le hr1).trans_eq ht'
  obtain ⟨H,hH⟩ := exists_nat_gt (3 / (t/2))
  have hpos : 0 < H := by
    have : (0 : ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast this
  have hheight : 3 < t/2 * (H : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < t/2)).mp hH
  refine ⟨H, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_log hu,
    eventually_power hu (((r+1)^H : ℕ) : ℝ), eventually_power hu H, eventually_power hu 2,
    eventually_power (show 0 < t/2 by positivity) 2] with k hk hl he hh h2 h2'
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  let B := ⌊(k : ℝ)^t⌋₊
  have hb : 0 < B := Nat.floor_pos.mpr (one_le_rpow hk1.le ht.le)
  have hbs : (B : ℝ) ≤ (k : ℝ)^t := Nat.floor_le (rpow_pos_of_pos hk0 _).le
  have hbl : (k : ℝ)^(t/2) ≤ B :=
    rpow_le_floor hk1.le h2' (by positivity) (by linarith)
  refine ⟨B, hk1, hpos, hb, hr, hη, hs, ?_, hl, he, hh,
    hbs.trans (rpow_le_rpow_of_exponent_le hk1.le htu), ?_, h2⟩
  · have he' : (k : ℝ)^3 < (B : ℝ)^H := by
      calc
        (k : ℝ)^3 = (k : ℝ)^(3 : ℝ) := by norm_num
        _ < (k : ℝ)^(t/2 * (H : ℝ)) := rpow_lt_rpow_of_exponent_lt hk1 hheight
        _ = ((k : ℝ)^(t/2))^H := rpow_mul_natCast hk0.le _ _
        _ ≤ _ := pow_le_pow_left₀ (rpow_pos_of_pos hk0 _).le hbl H
    exact_mod_cast he'
  · calc
      (B : ℝ)^r ≤ ((k : ℝ)^t)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) hbs r
      _ = (k : ℝ)^u := by rw [← rpow_mul_natCast hk0.le, ht']

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Simultaneous parent sampling with a weighted reservation cost

Use the Bernoulli subset distribution from the physical sampling proof.
A small charge per selected label controls the total volume, including
the case where a few labels individually carry very large charges.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Finset Physical.Sampling

variable {V : Type*} [DecidableEq V] {W : Finset V} {ρ h : ℝ}

/-- A singleton exponential moment with parameter log 2 is the ordinary
inclusion probability plus one. -/
theorem mean_indicator {x : V} (hx : x ∈ W) (ρ : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * (if x ∈ U then 1 else 0) = ρ := by
  have hm := exponential_moment (singleton_subset_iff.mpr hx) ρ (log 2)
  have eq (U : Finset V) :
      exp (((U ∩ {x}).card : ℝ) * log 2) = 1 + if x ∈ U then 1 else 0 := by
    by_cases hx' : x ∈ U
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx'), card_singleton,
        Nat.cast_one, one_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [hx']
      norm_num
    · have he : U ∩ {x} = ∅ := by
        ext y
        by_cases e : y = x <;> simp [e, hx']
      simp [he, hx']
  simp only [eq, mul_add, mul_one, sum_add_distrib, total, card_singleton, pow_one,
    exp_log (by norm_num : (0 : ℝ) < 2)] at hm
  linarith

/-- Expected total charge under the subset distribution. -/
theorem mean_cost (W : Finset V) (ρ : ℝ) (f : V → ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * ∑ x ∈ U, f x = ρ * ∑ x ∈ W, f x := by
  calc
    _ = ∑ U ∈ W.powerset, ∑ x ∈ W,
        prob W ρ U * (if x ∈ U then 1 else 0) * f x := by
      refine sum_congr rfl fun U hu => ?_
      simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum, ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hu)]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x hx => by rw [← sum_mul, mean_indicator hx]

private theorem risk_sum (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12)) :
    ∑ U ∈ W.powerset, prob W ρ U * ∑ S ∈ F, risk ρ S U < 1/2 := by
  calc
    _ = ∑ S ∈ F, ∑ U ∈ W.powerset, prob W ρ U * risk ρ S U := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ F, 2 * exp (-(h / 12)) := by
      apply sum_le_sum
      intro S hs
      exact (mean_risk (sets S hs) lo hi).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [big S hs])) (by norm_num))
    _ = 2 * F.card / exp (h / 12) := by
      rw [sum_const, nsmul_eq_mul, exp_neg]
      ring
    _ < 1/2 := (div_lt_iff₀ (exp_pos _)).mpr (by linarith)

/-- All requested events hold and total charge is less than one. -/
theorem sample_charged (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12))
    (f : V → ℝ) (nonneg : ∀ x, 0 ≤ f x) (cost : ρ * ∑ x ∈ W, f x ≤ 1/2) :
    ∃ U ⊆ W, (∑ x ∈ U, f x) < 1 ∧
      ∀ S ∈ F, ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) := by
  obtain ⟨U, hu, good⟩ : ∃ U ∈ W.powerset,
      (∑ x ∈ U, f x) + (∑ S ∈ F, risk ρ S U) < 1 := by
    by_contra! bad
    have hle : 1 ≤ ∑ U ∈ W.powerset, prob W ρ U *
        ((∑ x ∈ U, f x) + (∑ S ∈ F, risk ρ S U)) := by
      calc
        1 = ∑ U ∈ W.powerset, prob W ρ U := (total W ρ).symm
        _ ≤ _ := sum_le_sum fun U hu =>
          le_mul_of_one_le_right (prob_nonneg lo hi W U) (bad U hu)
    simp only [mul_add, sum_add_distrib, mean_cost] at hle
    linarith [risk_sum F lo hi sets big few]
  refine ⟨U, mem_powerset.mp hu, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg (fun _ _ =>
      risk_nonneg _ _ _))) good
  · intro S hs
    have h1 : risk ρ S U < 1 := lt_of_le_of_lt
      ((single_le_sum (f := fun T => risk ρ T U) (fun _ _ => risk_nonneg _ _ _) hs).trans
        (le_add_of_nonneg_left (sum_nonneg (fun x _ => nonneg x)))) good
    exact (risk_safe h1).1

/-- Weighted variant with separate size and volume constraints. -/
theorem sample_weighted (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12))
    (w : V → ℕ) {size volume : ℝ} (hs : 0 < size) (hv : 0 < volume)
    (sc : 4 * ρ * W.card ≤ size) (vc : 4 * ρ * (∑ x ∈ W, (w x : ℝ)) ≤ volume) :
    ∃ U ⊆ W, (U.card : ℝ) ≤ size ∧ (∑ x ∈ U, (w x : ℝ)) ≤ volume ∧
      ∀ S ∈ F, ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) := by
  let f (x : V) : ℝ := 1 / size + w x / volume
  have eq (U : Finset V) : ∑ x ∈ U, f x =
      (U.card : ℝ) / size + (∑ x ∈ U, (w x : ℝ)) / volume := by
    unfold f
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    simp only [div_eq_mul_inv, one_mul, ← sum_mul]
  have cost : ρ * ∑ x ∈ W, f x ≤ 1/2 := by
    rw [eq, mul_add, ← mul_div_assoc, ← mul_div_assoc]
    have a : ρ * W.card / size ≤ 1/4 := (div_le_iff₀ hs).mpr (by linarith)
    have b : ρ * (∑ x ∈ W, (w x : ℝ)) / volume ≤ 1/4 :=
      (div_le_iff₀ hv).mpr (by linarith)
    linarith
  obtain ⟨U, sub, ok, valid⟩ := sample_charged F lo hi sets big few f
    (by intro x; unfold f; positivity) cost
  rw [eq] at ok
  refine ⟨U, sub, ?_, ?_, valid⟩
  · exact (div_le_one hs).mp ((le_add_of_nonneg_right (by positivity)).trans ok.le)
  · exact (div_le_one hv).mp ((le_add_of_nonneg_left (by positivity)).trans ok.le)

end LargeTransversals.Upper.Search.Parents

end
