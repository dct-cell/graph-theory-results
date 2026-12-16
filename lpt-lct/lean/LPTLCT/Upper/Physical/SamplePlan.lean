module

public import LPTLCT.Upper.Physical.Geometry
public import LPTLCT.Upper.Physical.NetworkBase
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

/-! # Finite Bernoulli sampling and exponential bounds

The sample is a subset of a finite ground set. Expanding a product computes
its exponential moments exactly. Two exponential terms then bound the risk
of either tail of a factor-two estimate. -/

namespace LargeTransversals.Upper.Physical.Sampling

open Finset

open Real

noncomputable section

variable {V : Type*} [DecidableEq V] {W S U : Finset V} {ρ : ℝ}

/-- Probability that the exact subset chosen is `U`. -/
def prob (W : Finset V) (ρ : ℝ) (U : Finset V) : ℝ :=
  ρ ^ U.card * (1 - ρ) ^ (W \ U).card

theorem prob_nonneg (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (W U : Finset V) :
    0 ≤ prob W ρ U :=
  mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _)

theorem total (W : Finset V) (ρ : ℝ) : ∑ U ∈ W.powerset, prob W ρ U = 1 := by
  have e : ρ + (1 - ρ) = 1 := by ring
  simpa only [e,prod_const,one_pow,prob] using
    (prod_add (fun _ : V => ρ) (fun _ => 1 - ρ) W).symm

private theorem marked_product (U S : Finset V) (a : ℝ) :
    (∏ v ∈ U, if v ∈ S then a else 1) = a ^ (U ∩ S).card := by
  rw [← prod_filter,filter_mem_eq_inter,prod_const]

theorem exponential_moment (sub : S ⊆ W) (ρ a : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * exp ((U ∩ S).card * a) =
      (1 + ρ * (exp a - 1)) ^ S.card := by
  let f : V → ℝ := fun v => ρ * (if v ∈ S then exp a else 1)
  have sum : (∏ v ∈ W, (f v + (1 - ρ))) = (1 + ρ * (exp a - 1)) ^ S.card := by
    calc
      _ = ∏ v ∈ W, if v ∈ S then (1 + ρ * (exp a - 1)) else 1 := by
        refine prod_congr rfl fun v _ => ?_
        by_cases h : v ∈ S <;> simp only [f,h,ite_true,ite_false] <;> ring
      _ = _ := by rw [marked_product,inter_eq_right.mpr sub]
  rw [← sum,prod_add f (fun _ => 1 - ρ)]
  refine sum_congr rfl fun U _ => ?_
  dsimp [f,prob]
  rw [prod_mul_distrib,marked_product,prod_const,prod_const,exp_nat_mul]
  ring

theorem moment_bound (sub : S ⊆ W) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (a z : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * exp ((U ∩ S).card * a + z) ≤
      exp (ρ * S.card * (exp a - 1) + z) := by
  have ne : 0 ≤ 1 + ρ * (exp a - 1) := by
    linarith [mul_nonneg lo (exp_pos a).le]
  have base : 1 + ρ * (exp a - 1) ≤ exp (ρ * (exp a - 1)) := by
    rw [add_comm]
    exact add_one_le_exp _
  simp only [exp_add,← mul_assoc,← sum_mul,exponential_moment sub]
  apply mul_le_mul_of_nonneg_right _ (exp_pos z).le
  rw [show ρ * (S.card : ℝ) * (exp a - 1) = (S.card : ℝ) * (ρ * (exp a - 1)) by ring,
    exp_nat_mul]
  exact pow_le_pow_left₀ ne base _

/-- The two terms exceed one at the lower and upper failures respectively. -/
def risk (ρ : ℝ) (S U : Finset V) : ℝ :=
  exp ((U ∩ S).card * (-1 / 2 : ℝ) + ρ * S.card / 4) +
  exp ((U ∩ S).card * (1 / 4 : ℝ) + -(ρ * S.card / 2))

theorem risk_nonneg (ρ : ℝ) (S U : Finset V) : 0 ≤ risk ρ S U :=
  add_nonneg (exp_pos _).le (exp_pos _).le

theorem risk_safe (ok : risk ρ S U < 1) :
    ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) ∧
      ((U ∩ S).card : ℝ) ≤ 2 * ρ * S.card := by
  have small := exp_lt_one_iff.mp
    (lt_of_le_of_lt (le_add_of_nonneg_right (exp_pos _).le) ok)
  have large := exp_lt_one_iff.mp
    (lt_of_le_of_lt (le_add_of_nonneg_left (exp_pos _).le) ok)
  constructor <;> linarith

private theorem lower_factor : exp (-1 / 2) ≤ 2 / 3 := by
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (1/2)]

private theorem upper_factor : exp (1 / 4) ≤ 4 / 3 := by
  apply (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1 / 4)
    (by norm_num)).trans
  norm_num

theorem mean_risk (sub : S ⊆ W) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    ∑ U ∈ W.powerset, prob W ρ U * risk ρ S U ≤
      2 * exp (-(ρ * S.card / 12)) := by
  have pos : 0 ≤ ρ * S.card := mul_nonneg lo (Nat.cast_nonneg _)
  simp only [risk,mul_add,sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · refine (moment_bound sub lo hi _ _).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left lower_factor pos]
  · refine (moment_bound sub lo hi _ _).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left upper_factor pos]

end

end LargeTransversals.Upper.Physical.Sampling

end

section

/-! # Simultaneous factor-two sampling

An arbitrary family can be prescribed before the sample is chosen. The
only size requirement is the displayed comparison between the number of
tests and the expected count threshold. -/

namespace LargeTransversals.Upper.Physical

open Finset

open Real Sampling

variable {V : Type*} [DecidableEq V] {W : Finset V} {ρ h : ℝ}

private theorem sample_risk (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (small : 2 * (F.card : ℝ) < exp (h / 12)) :
    ∃ U ⊆ W, ∀ S ∈ F, risk ρ S U < 1 := by
  by_contra! fail
  have bad : ∀ U ∈ W.powerset, 1 ≤ ∑ S ∈ F, risk ρ S U := by
    intro U hu
    obtain ⟨S,hs,hit⟩ := fail U (mem_powerset.mp hu)
    exact hit.trans (single_le_sum (f := fun S => risk ρ S U) (fun _ _ => risk_nonneg _ _ _) hs)
  have lt : (1 : ℝ) < 1 := calc
    1 = ∑ U ∈ W.powerset, prob W ρ U := (total W ρ).symm
    _ ≤ ∑ U ∈ W.powerset, prob W ρ U * ∑ S ∈ F, risk ρ S U := by
      exact sum_le_sum fun U hu => le_mul_of_one_le_right (prob_nonneg lo hi W U) (bad U hu)
    _ = ∑ S ∈ F, ∑ U ∈ W.powerset, prob W ρ U * risk ρ S U := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ F, 2 * exp (-(h / 12)) := by
      apply sum_le_sum
      intro S hs
      refine (mean_risk (sets S hs) lo hi).trans ?_
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [big S hs])) (by norm_num)
    _ = 2 * F.card / exp (h / 12) := by
      rw [sum_const,nsmul_eq_mul,exp_neg]
      ring
    _ < 1 := (div_lt_one (exp_pos _)).mpr small
  exact (lt_irrefl _) lt

/-- Exact finite form of the sampling rule, with real sampling rate `ρ` and
expected count threshold `h`. Tests below the threshold are ignored. -/
theorem sample_exp (W : Finset V) (F : Finset (Finset V)) (ρ h : ℝ)
    (few : 2 * ((F.card : ℝ) + 1) < exp (h / 12))
    (sets : ∀ S ∈ F, S ⊆ W) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (total : h ≤ ρ * W.card) :
    ∃ U ⊆ W, (U.card : ℝ) ≤ 2 * ρ * W.card ∧
      ∀ S ∈ F, h ≤ ρ * S.card →
        ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) ∧
          ((U ∩ S).card : ℝ) ≤ 2 * ρ * S.card := by
  classical
  let B := insert W (F.filter (fun S => h ≤ ρ * S.card))
  have count : B.card ≤ F.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_filter_le _ _) _)
  have incl : ∀ S ∈ B, S ⊆ W := by
    intro S hs
    rcases mem_insert.mp hs with rfl | big
    · exact Subset.refl _
    exact sets S (mem_filter.mp big).1
  have valid : ∀ S ∈ B, h ≤ ρ * S.card := by
    intro S hs
    rcases mem_insert.mp hs with rfl | big
    · exact total
    exact (mem_filter.mp big).2
  have small : 2 * (B.card : ℝ) < exp (h / 12) := by
    have le : (B.card : ℝ) ≤ (F.card : ℝ) + 1 := by exact_mod_cast count
    linarith
  obtain ⟨U,sub,all⟩ := sample_risk B lo hi incl valid small
  have upper := (risk_safe (all W (mem_insert_self _ _))).2
  rw [inter_eq_left.mpr sub] at upper
  exact ⟨U,sub,upper,fun S hs big =>
    risk_safe (all S (mem_insert_of_mem (mem_filter.mpr ⟨hs,big⟩)))⟩

end LargeTransversals.Upper.Physical

end

section

/-! # A polynomial number of tests

A positive power of the ambient parameter dominates the logarithm of the
number of sections. This threshold is uniform in the ground set, the
probability and the tested family. -/

namespace LargeTransversals.Upper.Physical.Sampling

open Finset

open Real Filter

theorem polynomial_tests (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ k ∧ 1000 ≤ (k : ℝ) ^ (η / 2) ∧
      2 * ((k : ℝ) ^ 15 + 1) < exp ((k : ℝ) ^ (η / 2) / 12) := by
  have half : 0 < η / 2 := by linarith
  have small := (isLittleO_log_rpow_atTop half).def (by norm_num : (0 : ℝ) < 1 / 1000)
  have large : ∀ᶠ x : ℝ in atTop, 1000 ≤ x ^ (η / 2) :=
    (tendsto_rpow_atTop half).eventually (eventually_ge_atTop _)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (small.and large)
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨max 2 n,fun k hk => ?_⟩
  obtain ⟨k2,kn⟩ := max_le_iff.mp hk
  have k2' : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have kp : 0 < (k : ℝ) := by linarith
  have k1 : (1 : ℝ) ≤ k := by linarith
  obtain ⟨low,high⟩ := ht k (hn.le.trans (Nat.cast_le.mpr kn))
  change ‖log (k : ℝ)‖ ≤ (1 / 1000 : ℝ) * ‖(k : ℝ) ^ (η / 2)‖ at low
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg k1),
    abs_of_nonneg (rpow_pos_of_pos kp _).le] at low
  refine ⟨k2,high,?_⟩
  calc
    2 * ((k : ℝ) ^ 15 + 1) ≤ 4 * (k : ℝ) ^ 15 := by linarith [one_le_pow₀ k1 (n := 15)]
    _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 15 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (k : ℝ) ^ 17 := (pow_add _ 2 15).symm
    _ < _ := by
      apply (log_lt_iff_lt_exp (by positivity : 0 < (k : ℝ) ^ 17)).mp
      rw [log_pow]
      norm_num
      linarith

end LargeTransversals.Upper.Physical.Sampling

end

section

/-! # Uniform sampling of contiguous row sections

A row may have no marks. A nonempty section is determined by its offset
and its length. The total number of tests is thus at most the square of
the total number of marks, even when many rows are empty. -/

namespace LargeTransversals.Upper.Physical

open Finset

open Real

/-- Sampling over a prescribed polynomial family of subsets. The ambient
set and the sampling probability may be chosen after the threshold `k₀`. -/
theorem sample (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V : Type*} [DecidableEq V]
      (W : Finset V) (F : Finset (Finset V)) (ρ : ℝ),
    F.card ≤ k ^ 15 → (∀ S ∈ F, S ⊆ W) → 0 ≤ ρ → ρ ≤ 1 →
    (k : ℝ) ^ η ≤ ρ * W.card →
    ∃ U ⊆ W, (U.card : ℝ) ≤ 2 * ρ * W.card ∧
      ∀ S ∈ F, (k : ℝ) ^ (η / 2) ≤ ρ * S.card →
        ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) ∧ ((U ∩ S).card : ℝ) ≤ 2 * ρ * S.card := by
  obtain ⟨k₀,hk₀⟩ := Sampling.polynomial_tests η hη
  refine ⟨k₀,?_⟩
  intro k hk V _ W F ρ size sub lo hi big
  obtain ⟨two,_,few⟩ := hk₀ k hk
  have one : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have expected : (k : ℝ) ^ (η / 2) ≤ ρ * W.card :=
    (rpow_le_rpow_of_exponent_le one (by linarith)).trans big
  have size' : (F.card : ℝ) ≤ (k : ℝ) ^ 15 := by exact_mod_cast size
  exact sample_exp W F ρ _ (by linarith) sub lo hi expected

namespace Sampling

variable {V I : Type*} [DecidableEq V] {W S : Finset V} {L M : List V}

/-- All sets of labels needed for nonempty sections of one row. -/
def sections (L : List V) : Finset (Finset V) :=
  ((range L.length) ×ˢ (range L.length)).image
    (fun p => ((L.drop p.1).take (p.2 + 1)).toFinset)

theorem sections_size (L : List V) :
    (sections L).card ≤ L.length * L.length := by
  refine card_image_le.trans ?_
  rw [card_product,card_range]

theorem section_subset (h : S ∈ sections L) : S ⊆ L.toFinset := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  intro v hv
  exact List.mem_toFinset.mpr (List.drop_subset _ _ (List.take_subset _ _
    (List.mem_toFinset.mp hv)))

theorem section_mem (inside : M <:+: L) (pos : 0 < M.length) :
    M.toFinset ∈ sections L := by
  obtain ⟨B,C,rfl⟩ := inside
  apply mem_image.mpr
  refine ⟨(B.length,M.length - 1),?_,?_⟩
  · simp only [mem_product,mem_range,List.length_append]
    omega
  · simp only [Nat.sub_add_cancel pos,List.append_assoc,List.drop_left,List.take_left]

variable [Fintype I]

theorem rows_size (rows : I → List V) :
    (univ.biUnion (fun i => sections (rows i))).card ≤ (∑ i, (rows i).length) ^ 2 := by
  calc
    _ ≤ ∑ i, (sections (rows i)).card := card_biUnion_le
    _ ≤ ∑ i, (rows i).length * (∑ j, (rows j).length) := by
      exact sum_le_sum fun i _ => (sections_size _).trans
        (Nat.mul_le_mul_left _ (single_le_sum (f := fun j => (rows j).length)
          (fun _ _ => Nat.zero_le _) (mem_univ i)))
    _ = _ := by rw [← sum_mul,sq]

end Sampling

open Sampling

/-- A single sample controls all contiguous sections of the given rows.
The rows have no repeated label internally. Labels may recur on different
rows, and the section lengths need not be fixed in advance. -/
theorem sample_rows (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V I : Type*} [DecidableEq V] [Fintype I]
      (W : Finset V) (rows : I → List V) (ρ : ℝ),
    (∑ i, (rows i).length) ≤ k ^ 3 → (∀ i, (rows i).Nodup) →
    (∀ i, (rows i).toFinset ⊆ W) → 0 ≤ ρ → ρ ≤ 1 →
    (k : ℝ) ^ η ≤ ρ * W.card →
    ∃ U ⊆ W, (U.card : ℝ) ≤ 2 * ρ * W.card ∧
      ∀ i (S : List V), S <:+: rows i → (k : ℝ) ^ (η / 2) ≤ ρ * S.length →
        ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) ∧
          ((U ∩ S.toFinset).card : ℝ) ≤ 2 * ρ * S.length := by
  obtain ⟨k₀,hk₀⟩ := sample η hη
  refine ⟨max 1 k₀,?_⟩
  intro k hk V I _ _ W rows ρ size nd sub lo hi big
  obtain ⟨kp,large⟩ := max_le_iff.mp hk
  let F := univ.biUnion (fun i => sections (rows i))
  have small : F.card ≤ k ^ 15 := calc
    _ ≤ _ := rows_size rows
    _ ≤ (k ^ 3) ^ 2 := Nat.pow_le_pow_left size _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right kp (by decide)
  have sets : ∀ S ∈ F, S ⊆ W := by
    intro S hs
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hs
    exact (section_subset hit).trans (sub i)
  obtain ⟨U,uw,uc,density⟩ := hk₀ k large W F ρ small sets lo hi big
  refine ⟨U,uw,uc,?_⟩
  intro i S ins high
  have pos : 0 < S.length := by
    have kp' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from kp)
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,mul_zero] at high
    exact (not_le_of_gt (rpow_pos_of_pos kp' _)) high
  have mem : S.toFinset ∈ F :=
    mem_biUnion.mpr ⟨i,mem_univ _,section_mem ins pos⟩
  have eq := List.toFinset_card_of_nodup ((nd i).sublist ins.sublist)
  have hit := density _ mem
  rw [eq] at hit
  exact hit high

end LargeTransversals.Upper.Physical

end

section

/-! # Sampling estimates uniform over the tile length

The admissible tile length may depend on a path chosen after the sample.
The estimates below therefore quantify over all lengths in one conclusion. -/

namespace LargeTransversals.Upper.Physical

open Finset

open Real

/-- A section of at least one thousandth of an admissible tile has enough
expected marks for the simultaneous estimate. -/
theorem section_threshold {k R n : ℕ} {η ρ : ℝ}
    (kp : 0 < k) (large : 1000 ≤ (k : ℝ) ^ (η / 2))
    (lo : 0 ≤ ρ) (cut : (k : ℝ) ^ η ≤ ρ * R) (size : R ≤ 1000 * n) :
    (k : ℝ) ^ (η / 2) ≤ ρ * n := by
  have kpos : (0 : ℝ) < k := by exact_mod_cast kp
  have low : (k : ℝ) ^ (η / 2) * (k : ℝ) ^ (η / 2) = (k : ℝ) ^ η := by
    rw [← rpow_add kpos, add_halves]
  have upper : (R : ℝ) ≤ 1000 * n := by exact_mod_cast size
  have ne := (rpow_pos_of_pos kpos (η / 2)).le
  linarith [mul_le_mul_of_nonneg_right large ne,mul_le_mul_of_nonneg_left upper lo]

/-- One set of sampled labels suffices for every later choice of tile
length `R` with `k^η ≤ ρR`. -/
theorem sample_scales (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V I : Type*} [DecidableEq V] [Fintype I]
      (W : Finset V) (rows : I → List V) (ρ : ℝ),
    (∑ i, (rows i).length) ≤ k ^ 3 → (∀ i, (rows i).Nodup) →
    (∀ i, (rows i).toFinset ⊆ W) → 0 ≤ ρ → ρ ≤ 1 →
    (k : ℝ) ^ η ≤ ρ * W.card →
    ∃ U ⊆ W, (U.card : ℝ) ≤ 2 * ρ * W.card ∧
      ∀ R : ℕ, (k : ℝ) ^ η ≤ ρ * R →
      ∀ i (S : List V), S <:+: rows i → R ≤ 1000 * S.length →
        ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) ∧
          ((U ∩ S.toFinset).card : ℝ) ≤ 2 * ρ * S.length := by
  obtain ⟨k₀,hk₀⟩ := sample_rows η hη
  obtain ⟨k₁,hk₁⟩ := Sampling.polynomial_tests η hη
  refine ⟨max k₀ k₁,?_⟩
  intro k hk V I _ _ W rows ρ size nd sub lo hi big
  obtain ⟨a,b⟩ := max_le_iff.mp hk
  obtain ⟨kp,high,_⟩ := hk₁ k b
  obtain ⟨U,uw,uc,hit⟩ := hk₀ k a W rows ρ size nd sub lo hi big
  exact ⟨U,uw,uc,fun _ cut i S inside sh =>
    hit i S inside (section_threshold (by omega) high lo cut sh)⟩

/-- From a section of positive sampling density choose an actual mark not
carrying any of the forbidden labels. -/
theorem sample_avoiding {V : Type*} [DecidableEq V] {U B : Finset V}
    {S : List V} {ρ : ℝ}
    (sampled : ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ))
    (few : (B.card : ℝ) < ρ * S.length / 2) :
    ∃ x ∈ S, x ∈ U ∧ x ∉ B := by
  by_contra! all
  have sub : U ∩ S.toFinset ⊆ B := by
    intro x hx
    obtain ⟨hu,hs⟩ := mem_inter.mp hx
    exact all x (List.mem_toFinset.mp hs) hu
  exact (not_le_of_gt (few.trans_le sampled)) (Nat.cast_le.mpr (card_le_card sub))

end LargeTransversals.Upper.Physical

end

section

/-! # Applying section sampling to the physical receiving rows

Distinct marks in a row have distinct departure vertices, and distinct rows
have disjoint starts. This gives the required polynomial bound without any
separate assumption on the number of rows. -/

namespace LargeTransversals.Upper.Physical

open Finset

open SimpleGraph

namespace Receivers

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U : Finset V} {m s L b T r₀ Δ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    (X : Receivers C H r₀ Δ)

theorem ordered_subset (W : Finset V) (i : Fin m) : (X.ordered W i).toFinset ⊆ W := by
  rw [X.ordered_set]
  exact inter_subset_left

theorem ordered_bound (W : Finset V) (i : Fin m) :
    (X.ordered W i).length ≤ (R.row i).J.card := by
  rw [X.ordered_len]
  refine card_le_card_of_injOn (fun y => (R.row i).path.getVert (X.pos i y)) ?_ ?_
  · intro y hy
    have e := (X.mem_marks.mp hy).2
    change (R.row i).path.getVert (X.pos i y) ∈ (R.row i).J
    rw [X.get_pos e]
    exact X.start_mem e
  intro y hy z hz same
  have e := (X.mem_marks.mp hy).2
  have f := (X.mem_marks.mp hz).2
  change (R.row i).path.getVert (X.pos i y) = (R.row i).path.getVert (X.pos i z) at same
  rw [X.get_pos e,X.get_pos f] at same
  by_contra ne
  apply disjoint_left.mp (C.line_disjoint (X.sub e) (X.sub f) ne) (X.spoke e).x_mem
  rw [same]
  exact (X.spoke f).x_mem

theorem ordered_total (W : Finset V) :
    (∑ i, (X.ordered W i).length) ≤ Fintype.card V := by
  have dis : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i => (R.row i).J) := fun _ _ _ _ ne => R.starts ne
  calc
    _ ≤ ∑ i, (R.row i).J.card := sum_le_sum fun i _ => X.ordered_bound W i
    _ = (univ.biUnion fun i => (R.row i).J).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_univ _

theorem marks_eq_sample (uw : U ⊆ W) (i : Fin m) :
    U ∩ (X.ordered W i).toFinset = X.marks U i := by
  rw [X.ordered_set, marks,← inter_assoc,inter_eq_left.mpr uw]
  rfl

variable {ρ η : ℝ} {k t : ℕ}

/-- Any long row has the asserted lower fraction on its entire length. -/
theorem sampled_marks (uw : U ⊆ W) (lo : 0 ≤ ρ)
    (many : (k : ℝ) ^ (η / 2) ≤ ρ * t)
    (density : ∀ i (S : List V), S <:+: X.ordered W i →
      (k : ℝ) ^ (η / 2) ≤ ρ * S.length →
        ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ))
    (i : Fin m) (len : t ≤ (X.ordered W i).length) :
    ρ * t / 2 ≤ ((X.marks U i).card : ℝ) := by
  have comp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr len : (t : ℝ) ≤ _) lo
  have mass := density i _ (List.infix_refl _) (many.trans comp)
  rw [X.marks_eq_sample uw] at mass
  linarith

/-- At least two distinct sampled labels on the receiving row. -/
theorem two_marks (uw : U ⊆ W) (lo : 0 ≤ ρ)
    (big : 4 ≤ ρ * t) (many : (k : ℝ) ^ (η / 2) ≤ ρ * t)
    (density : ∀ i (S : List V), S <:+: X.ordered W i →
      (k : ℝ) ^ (η / 2) ≤ ρ * S.length →
        ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ))
    (i : Fin m) (len : t ≤ (X.ordered W i).length) :
    2 ≤ (X.marks U i).card := by
  have low := X.sampled_marks uw lo many density i len
  have le : (2 : ℝ) ≤ (X.marks U i).card := by linarith
  exact_mod_cast le

end Receivers

end LargeTransversals.Upper.Physical

end

section

/-! # A sample for the receiving rows

The choice of labels is made once, before the missed path and hence the
length of a tile are known. The same set supports both the large-row and
the section estimates. -/

namespace LargeTransversals.Upper.Physical

open Finset

open SimpleGraph

namespace Receivers

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U : Finset V} {m s L b T r₀ Δ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-- The simultaneous sampling conditions used in the closing argument. -/
structure Sampled (X : Receivers C H r₀ Δ) (W U : Finset V)
    (k : ℕ) (ρ η : ℝ) : Prop where
  sub : U ⊆ W
  size : (U.card : ℝ) ≤ 2 * ρ * W.card
  nonneg : 0 ≤ ρ
  positive : 0 < k
  threshold : 1000 ≤ (k : ℝ) ^ (η / 2)
  counts : ∀ i (S : List V), S <:+: X.ordered W i →
    (k : ℝ) ^ (η / 2) ≤ ρ * S.length →
    ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) ∧
      ((U ∩ S.toFinset).card : ℝ) ≤ 2 * ρ * S.length

variable {X : Receivers C H r₀ Δ} {k : ℕ} {ρ η : ℝ}

theorem Sampled.bounds (p : X.Sampled W U k ρ η) (r : ℕ) (cut : (k : ℝ) ^ η ≤ ρ * r)
    (i : Fin m) (S : List V) (ins : S <:+: X.ordered W i) (size : r ≤ 1000 * S.length) :
    ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) ∧
      ((U ∩ S.toFinset).card : ℝ) ≤ 2 * ρ * S.length :=
  p.counts i S ins (section_threshold p.positive p.threshold p.nonneg cut size)

theorem Sampled.scale (p : X.Sampled W U k ρ η) (r : ℕ) (cut : (k : ℝ) ^ η ≤ ρ * r)
    (i : Fin m) (S : List V) (ins : S <:+: X.ordered W i) (size : r ≤ 1000 * S.length) :
    ρ * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) :=
  (p.bounds r cut i S ins size).1

theorem Sampled.two (p : X.Sampled W U k ρ η) {t : ℕ}
    (many : (k : ℝ) ^ (η / 2) ≤ ρ * t)
    (i : Fin m) (len : t ≤ (X.ordered W i).length) : 2 ≤ (X.marks U i).card :=
  X.two_marks p.sub p.nonneg ((show (4:ℝ) ≤ 1000 by norm_num).trans (p.threshold.trans many))
    many (fun j S ins high => (p.counts j S ins high).1) i len

theorem Sampled.hit (p : X.Sampled W U k ρ η) (r : ℕ) (cut : (k : ℝ) ^ η ≤ ρ * r)
    (i : Fin m) (S : List V) (ins : S <:+: X.ordered W i) (size : r ≤ 1000 * S.length) :
    ∃ v ∈ S, v ∈ U := by
  have high := section_threshold p.positive p.threshold p.nonneg cut size
  have ne : 0 < (U ∩ S.toFinset).card := by
    have pos : (0 : ℝ) < ((U ∩ S.toFinset).card : ℝ) := by
      linarith [p.threshold,p.scale r cut i S ins size]
    exact_mod_cast pos
  obtain ⟨v,hv⟩ := card_pos.mp ne
  exact ⟨v,List.mem_toFinset.mp (mem_inter.mp hv).2,(mem_inter.mp hv).1⟩

end Receivers

/-- Sample the labels of a given receiving system. The only ambient size
input is the bound on the number of graph vertices. -/
theorem sample_receivers (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
      {F : Set (Finset V)} {D H : Finset V} {m s L b T r₀ Δ : ℕ}
      {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
      (X : Receivers C H r₀ Δ) (W : Finset V) (ρ : ℝ),
    Fintype.card V ≤ k ^ 3 → 0 ≤ ρ → ρ ≤ 1 → (k : ℝ) ^ η ≤ ρ * W.card →
    ∃ U, X.Sampled W U k ρ η := by
  obtain ⟨k₀,hk₀⟩ := sample_rows η hη
  obtain ⟨k₁,hk₁⟩ := Sampling.polynomial_tests η hη
  refine ⟨max k₀ k₁,?_⟩
  intro k hk V _ _ G F D H m s L b T r₀ Δ R A C X W ρ size lo hi big
  obtain ⟨a,b⟩ := max_le_iff.mp hk
  obtain ⟨kp,high,_⟩ := hk₁ k b
  obtain ⟨U,uw,uc,count⟩ := hk₀ k a W (X.ordered W) ρ
    ((X.ordered_total W).trans size) (X.ordered_nodup W) (X.ordered_subset W) lo hi big
  exact ⟨U,uw,uc,lo,by omega,high,count⟩

end LargeTransversals.Upper.Physical

end

section

/-! # Sampling at a power of the search parameter

All exponents may vary with the current level. The lower bound on the
number of trials is uniform in those exponents. The same observation
turns a lower bound on a tile size into the section sampling hypothesis. -/

namespace LargeTransversals.Upper.Physical

open Finset

open SimpleGraph Real Filter

/-- A lower bound on the count before sampling implies the required
expected count. -/
theorem sample_power_count {w η : ℝ} {k n : ℕ} (pos : 0 < k)
    (many : (k : ℝ) ^ (w + η) ≤ n) :
    (k : ℝ) ^ η ≤ (k : ℝ) ^ (-w) * n := by
  have kp : (0 : ℝ) < k := by exact_mod_cast pos
  calc
    (k : ℝ) ^ η = (k : ℝ) ^ (-w) * (k : ℝ) ^ (w + η) := by
      rw [← rpow_add kp,neg_add_cancel_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left many (rpow_pos_of_pos kp _).le

namespace Receivers.Sampled

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U : Finset V} {m s L b T r₀ Δ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {X : Receivers C H r₀ Δ} {k : ℕ} {ρ η w : ℝ}

theorem power_large (p : X.Sampled W U k ρ η) : 1000000 ≤ (k : ℝ) ^ η := by
  have kp : (0 : ℝ) < k := by exact_mod_cast p.positive
  have sq : (k : ℝ) ^ η = (k : ℝ) ^ (η / 2) * (k : ℝ) ^ (η / 2) := by
    rw [← rpow_add kp,add_halves]
  rw [sq]
  nlinarith [p.threshold]

/-- The sample is small enough for pruning in the tile-label graph. -/
theorem sparse (p : X.Sampled W U k ρ η) (thin : ρ * (k : ℝ) ^ η ≤ 1) :
    100000 * U.card ≤ W.card := by
  have h : 100000 * (2 * ρ) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left p.power_large p.nonneg,p.nonneg]
  have bound : 100000 * (U.card : ℝ) ≤ W.card := by
    calc
      _ ≤ 100000 * (2 * ρ * W.card) := mul_le_mul_of_nonneg_left p.size (by norm_num)
      _ = 100000 * (2 * ρ) * W.card := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) h
  exact_mod_cast bound

theorem sparse_power (p : X.Sampled W U k ((k : ℝ) ^ (-w)) η) (thin : η ≤ w) :
    100000 * U.card ≤ W.card := by
  have kp := p.positive
  have one : (1 : ℝ) ≤ k := by exact_mod_cast kp
  apply p.sparse
  rw [← rpow_add (show (0 : ℝ) < k by linarith)]
  exact rpow_le_one_of_one_le_of_nonpos one (by linarith)

theorem scale_power (p : X.Sampled W U k ((k : ℝ) ^ (-w)) η)
    (r : ℕ) (big : (k : ℝ) ^ (w + η) ≤ r) :
    ∀ i (S : List V), S <:+: X.ordered W i → r ≤ 1000 * S.length →
      (k : ℝ) ^ (-w) * S.length / 2 ≤ ((U ∩ S.toFinset).card : ℝ) :=
  p.scale r (sample_power_count p.positive big)

theorem two_power (p : X.Sampled W U k ((k : ℝ) ^ (-w)) η)
    {t : ℕ} (big : (k : ℝ) ^ (w + η / 2) ≤ t)
    (i : Fin m) (len : t ≤ (X.ordered W i).length) : 2 ≤ (X.marks U i).card :=
  p.two (sample_power_count p.positive big) i len

theorem size_power (p : X.Sampled W U k ((k : ℝ) ^ (-w)) η)
    {z : ℝ} (upper : (W.card : ℝ) ≤ (k : ℝ) ^ z) :
    (U.card : ℝ) ≤ (k : ℝ) ^ (z - w + η) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast p.positive
  have h : (2 : ℝ) ≤ (k : ℝ) ^ η := by linarith [p.power_large]
  refine p.size.trans ?_
  calc
    _ ≤ (k : ℝ) ^ η * (k : ℝ) ^ (-w) * (k : ℝ) ^ z :=
      mul_le_mul (mul_le_mul_of_nonneg_right h p.nonneg) upper
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [← rpow_add kp,← rpow_add kp]
      congr 1
      ring

end Receivers.Sampled

/-- Eventual sampling for every admissible level of the physical search. -/
theorem sample_power (η : ℝ) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
      {F : Set (Finset V)} {D H Y : Finset V} {m s L b T r₀ Δ : ℕ}
      {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
      {ξ x : ℝ}, Search.Global G F D Y ξ x k → ∀ (X : Receivers C H r₀ Δ)
      (W : Finset V) (w : ℝ), 0 ≤ w → (k : ℝ) ^ (w + η) ≤ W.card →
      ∃ U, X.Sampled W U k ((k : ℝ) ^ (-w)) η := by
  obtain ⟨k₀,hk₀⟩ := sample_receivers η hη
  exact eventually_atTop.mpr ⟨k₀,fun k hk => by
    intro V _ _ G F D H Y m s L b T r₀ Δ R A C ξ x g X W w hw big
    have kp : 0 < k := by have := g.big; omega
    have one : (1 : ℝ) ≤ k := by exact_mod_cast kp
    have order : Fintype.card V ≤ k ^ 3 := by
      have bound : (Fintype.card V : ℝ) ≤ (k : ℝ) ^ (3:ℝ) := by
        refine g.order.trans (rpow_le_rpow_of_exponent_le one ?_)
        unfold Search.a
        linarith [g.pos]
      norm_cast at bound
    exact hk₀ k hk X W _ order (rpow_nonneg (Nat.cast_nonneg _) _)
      (rpow_le_one_of_one_le_of_nonpos one (neg_nonpos.mpr hw))
      (sample_power_count kp big)⟩

end LargeTransversals.Upper.Physical

end

section

/-! # A uniform logarithmic scale for the relay network

The number of grouping levels is fixed once the exponent margin is fixed.
A single logarithmic scale absorbs all factors depending on the level and
still has enough binary volume for the whole graph. -/

namespace LargeTransversals.Upper.Physical.Network.PlanChoice

open Finset

open Real Filter Search

variable {k J L : ℕ} {ξ : ℝ}

/-- Common estimates independent of the three variable exponents. -/
structure Base (ξ : ℝ) (k J L : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  large : 2 ≤ k
  levels : 0 < J
  depth : 4 ≤ (J : ℝ) * ξ
  log : 256 ≤ L
  volume : k ^ 8 ≤ 2 ^ L
  room : ((L ^ (32 * (J + 1)) : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ)

/-- Logarithmic parameter used by the finite grouping lemma. -/
def scale (k : ℕ) : ℕ := 256 + 10 * logK k

theorem binary_room (k : ℕ) : k ^ 8 ≤ 2 ^ scale k := by
  have h : k < 2 ^ logK k := Nat.lt_pow_succ_log_self (by decide) k
  calc
    k ^ 8 ≤ (2 ^ logK k) ^ 8 := Nat.pow_le_pow_left h.le _
    _ = 2 ^ (logK k * 8) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ scale k := Nat.pow_le_pow_right (by decide) (by unfold scale; omega)

private theorem scale_log (big : 2 ≤ k) :
    (scale k : ℝ) * log 2 ≤ 276 * log k := by
  have front : (2 : ℝ) ^ Nat.log 2 k ≤ k := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have sizes := log_le_log (by positivity) front
  rw [log_pow] at sizes
  have bound := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ k by exact_mod_cast big)
  unfold scale logK
  push_cast
  linarith

theorem scale_power {z : ℝ} (pos : 0 < z) :
    ∀ᶠ k : ℕ in atTop, (scale k : ℝ) ≤ (k : ℝ) ^ z := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have lim := (isLittleO_log_rpow_atTop pos).def (by positivity : 0 < log 2 / 276)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually lim] with k big low
  have one : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  change ‖log (k : ℝ)‖ ≤ log 2 / 276 * ‖(k : ℝ) ^ z‖ at low
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg one),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at low
  apply le_of_mul_le_mul_right _ l2
  linarith [scale_log big]

theorem eventual_base (pos : 0 < ξ) (small : ξ ≤ 1 / 1000) :
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, Base ξ k J (scale k) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (4 / ξ)
  have jpos : 0 < J := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 4 / ξ).trans hJ)
  have dep := ((div_lt_iff₀ pos).mp hJ).le
  let n := 32 * (J + 1)
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by unfold n; positivity)
  have ep : 0 < η ξ := by unfold η; positivity
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),scale_power (div_pos ep np)] with k big le
  refine ⟨pos,small,big,jpos,dep,by unfold scale; omega,binary_room k,?_⟩
  rw [Nat.cast_pow]
  calc
    _ ≤ ((k : ℝ) ^ (η ξ / n)) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) le n
    _ = _ := by rw [← rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ np.ne']

namespace Base

theorem one (g : Base ξ k J L) : (1 : ℝ) ≤ k :=
  by exact_mod_cast (show 1 ≤ k by have := g.large; omega)

theorem kpos (g : Base ξ k J L) : (0 : ℝ) < k :=
  zero_lt_one.trans_le g.one

theorem epos (g : Base ξ k J L) : 0 < η ξ := by
  unfold η
  exact div_pos g.pos (by norm_num)

theorem log_pos (g : Base ξ k J L) : 0 < L := by
  have := g.log
  omega

theorem absorb (g : Base ξ k J L) {r n : ℕ}
    (cost : n ≤ L ^ r) (ex : r ≤ 32 * (J + 1)) :
    (n : ℝ) ≤ (k : ℝ) ^ (η ξ) :=
  (Nat.cast_le.mpr (cost.trans (Nat.pow_le_pow_right g.log_pos ex))).trans g.room

theorem fixed (g : Base ξ k J L) {n : ℕ} (small : n ≤ 256) :
    (n : ℝ) ≤ (k : ℝ) ^ (η ξ) :=
  g.absorb (r := 1) (by rw [pow_one]; exact small.trans g.log) (by omega)

theorem two (g : Base ξ k J L) : (2 : ℝ) ≤ (k : ℝ) ^ (η ξ) := by
  exact_mod_cast g.fixed (n := 2) (by decide)

theorem splitting (g : Base ξ k J L) : (2 : ℝ) ^ J ≤ (k : ℝ) ^ (η ξ) := by
  have bound : 2 ≤ L := by have := g.log; omega
  exact_mod_cast g.absorb (Nat.pow_le_pow_left bound J) (by omega)

theorem coefficient (g : Base ξ k J L) :
    ((400 * 64 ^ J * L ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ) := by
  have a : 400 ≤ L ^ 2 := (show 400 ≤ 256 ^ 2 by decide).trans
    (Nat.pow_le_pow_left g.log 2)
  have b : 64 ≤ L := by have := g.log; omega
  apply g.absorb (r := 2 + J + 2) _ (by omega)
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a (Nat.pow_le_pow_left b J))

theorem steps (g : Base ξ k J L) :
    (((8 * (3 * L ^ 10 + 1)) ^ (J + 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ) := by
  have pos : 0 < L ^ 10 := pow_pos g.log_pos 10
  have b : 32 ≤ L := by have := g.log; omega
  have bound : 8 * (3 * L ^ 10 + 1) ≤ L ^ 11 := by
    rw [pow_succ' L 10]
    exact (show _ ≤ 32 * L ^ 10 by omega).trans (Nat.mul_le_mul_right _ b)
  apply g.absorb (r := 11 * (J + 1)) _ (by omega)
  rw [pow_mul]
  exact Nat.pow_le_pow_left bound _

theorem volume_bound (g : Base ξ k J L) {n : ℕ} (size : n ≤ k ^ 3) :
    (n + 1) ^ 2 ≤ 2 ^ L := by
  have kpos : 0 < k := by have := g.large; omega
  have h : n + 1 ≤ k ^ 4 := by
    rw [pow_succ' k 3]
    have kp : 0 < k ^ 3 := pow_pos kpos 3
    exact (show _ ≤ 2 * k ^ 3 by omega).trans (Nat.mul_le_mul_right _ g.large)
  exact (Nat.pow_le_pow_left h 2).trans ((pow_mul k 4 2).symm.le.trans g.volume)

end Base

end LargeTransversals.Upper.Physical.Network.PlanChoice

end

section

/-! # Rounding the parameters of a relay network

Round the local radius and budget up, and the requested number of labels
and the fan-out down. Rounding the fan-out at constant depth can cost a
factor of at most `2^J`, covered by the common logarithmic budget. -/

namespace LargeTransversals.Upper.Physical.Network.PlanChoice

open Finset

open Real Filter Search

variable {k J L : ℕ} {ξ f δ μ : ℝ}

/-- The relevant affine inequalities between the exponents. -/
structure Domain (ξ f δ μ : ℝ) : Prop where
  mu : 0 ≤ μ
  gap : α₀ ξ ≤ δ - μ
  slack : ξ ≤ f - 2 * δ
  upper : f ≤ 4 / 7

/-- A single plan for all five integer inputs of the grouping lemma. -/
noncomputable def build (ξ f δ μ : ℝ) (k J L : ℕ) : Plan where
  L := L
  u := ⌈(k : ℝ) ^ (f - δ)⌉₊
  d := ⌊(k : ℝ) ^ ((δ - μ) / J)⌋₊
  J := J
  K := ⌊(k : ℝ) ^ (1 - f + δ - 30 * η ξ)⌋₊
  M := ⌈(k : ℝ) ^ (f - δ + 14 * η ξ)⌉₊

namespace Base

variable (g : Base ξ k J L)
include g

theorem round_up {e : ℝ} (ep : 0 ≤ e) :
    (⌈(k : ℝ) ^ e⌉₊ : ℝ) ≤ (k : ℝ) ^ (e + η ξ) := by
  rw [rpow_add g.kpos]
  have low := one_le_rpow g.one ep
  have hi := mul_le_mul_of_nonneg_left g.two (rpow_pos_of_pos g.kpos e).le
  linarith [Nat.ceil_lt_add_one (rpow_pos_of_pos g.kpos e).le]

theorem round_down {e : ℝ} (ep : η ξ ≤ e) :
    (k : ℝ) ^ (e - η ξ) ≤ (⌊(k : ℝ) ^ e⌋₊ : ℝ) := by
  have low := one_le_rpow g.one (sub_nonneg.mpr ep)
  have hi := mul_le_mul_of_nonneg_left g.two (rpow_pos_of_pos g.kpos (e - η ξ)).le
  rw [← rpow_add g.kpos,sub_add_cancel] at hi
  linarith [Nat.lt_floor_add_one ((k : ℝ) ^ e)]

theorem jpos : (0 : ℝ) < J := Nat.cast_pos.mpr g.levels

theorem radix_eq (δ μ : ℝ) :
    ((k : ℝ) ^ ((δ - μ) / J)) ^ J = (k : ℝ) ^ (δ - μ) := by
  rw [← rpow_mul_natCast g.kpos.le,div_mul_cancel₀ _ g.jpos.ne']

theorem limit_hi (f δ μ : ℝ) :
    ((build ξ f δ μ k J L).limit : ℝ) ≤ (k : ℝ) ^ (δ - μ) := by
  change ((⌊(k : ℝ) ^ ((δ - μ) / J)⌋₊ ^ J : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow,← g.radix_eq δ μ]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (rpow_pos_of_pos g.kpos _).le) J

variable (h : Domain ξ f δ μ)
include h

theorem packet_power : 2 * η ξ ≤ δ - μ := by
  refine le_trans ?_ h.gap
  unfold η α₀
  linarith [g.pos]

theorem delta_pos : 0 ≤ δ := by linarith [g.packet_power h,h.mu,g.epos]

theorem cost_exp : η ξ ≤ f - δ := by
  have small : η ξ ≤ ξ := by unfold η; linarith [g.pos]
  linarith [g.delta_pos h,h.slack]

theorem target_exp : η ξ ≤ 1 - f + δ - 30 * η ξ := by
  have small : η ξ ≤ 1 / 1000 := by unfold η; linarith [g.small]
  linarith [g.delta_pos h,h.upper]

theorem d_hi : ((build ξ f δ μ k J L).d : ℝ) ≤ (k : ℝ) ^ (ξ / 4) := by
  have num : δ - μ ≤ 1 := by linarith [g.pos,h.slack,h.upper,h.mu]
  have quo : (δ - μ) / J ≤ ξ / 4 := by
    apply (div_le_iff₀ g.jpos).mpr
    linarith [g.depth]
  exact (Nat.floor_le (rpow_pos_of_pos g.kpos _).le).trans
    (rpow_le_rpow_of_exponent_le g.one quo)

theorem limit_lo :
    (k : ℝ) ^ (δ - μ - η ξ) ≤ ((build ξ f δ μ k J L).limit : ℝ) := by
  let base := (k : ℝ) ^ ((δ - μ) / J)
  have one : 1 ≤ base :=
    one_le_rpow g.one (div_nonneg (by linarith [g.packet_power h,g.epos]) g.jpos.le)
  have dn : (1 : ℕ) ≤ ⌊base⌋₊ := Nat.floor_pos.mpr one
  have real : (1 : ℝ) ≤ ⌊base⌋₊ := by exact_mod_cast dn
  have dbl : base ≤ 2 * (⌊base⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one base]
  have full : (k : ℝ) ^ (δ - μ) ≤ (2 : ℝ) ^ J * ((⌊base⌋₊ : ℝ) ^ J) := by
    rw [← g.radix_eq δ μ,← mul_pow]
    exact pow_le_pow_left₀ (zero_le_one.trans one) dbl _
  change _ ≤ ((⌊base⌋₊ ^ J : ℕ) : ℝ)
  rw [Nat.cast_pow]
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos g.kpos (η ξ))
  rw [← rpow_add g.kpos,show η ξ + (δ - μ - η ξ) = δ - μ by ring]
  exact full.trans (mul_le_mul_of_nonneg_right g.splitting (by positivity))

theorem packet : L ^ 32 ≤ (build ξ f δ μ k J L).d := by
  have low : (((L ^ 32) ^ J : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ) := by
    rw [← pow_mul]
    exact g.absorb le_rfl (by omega)
  have mid : (k : ℝ) ^ (η ξ) ≤ (k : ℝ) ^ (δ - μ - η ξ) :=
    rpow_le_rpow_of_exponent_le g.one (by linarith [g.packet_power h])
  apply (Nat.pow_le_pow_iff_left g.levels.ne').mp
  exact Nat.cast_le.mp (low.trans (mid.trans (g.limit_lo h)))

theorem scale : L ^ 32 ≤ (build ξ f δ μ k J L).u := by
  have small : ((L ^ 32 : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ) := g.absorb le_rfl (by omega)
  exact Nat.cast_le.mp (small.trans ((rpow_le_rpow_of_exponent_le g.one
    (g.cost_exp h)).trans (Nat.le_ceil _)))

theorem u_hi : ((build ξ f δ μ k J L).u : ℝ) ≤ (k : ℝ) ^ (f - δ + η ξ) :=
  g.round_up (g.epos.le.trans (g.cost_exp h))

theorem M_hi :
    ((build ξ f δ μ k J L).M : ℝ) ≤ (k : ℝ) ^ (f - δ + 15 * η ξ) := by
  rw [show f - δ + 15 * η ξ = f - δ + 14 * η ξ + η ξ by ring]
  exact g.round_up (by linarith [g.cost_exp h,g.epos])

omit h in
theorem K_hi (δ f μ : ℝ) :
    ((build ξ f δ μ k J L).K : ℝ) ≤ (k : ℝ) ^ (1 - f + δ - 30 * η ξ) :=
  Nat.floor_le (rpow_pos_of_pos g.kpos _).le

theorem K_lo :
    (k : ℝ) ^ (1 - f + δ - 31 * η ξ) ≤ ((build ξ f δ μ k J L).K : ℝ) := by
  rw [show 1 - f + δ - 31 * η ξ = 1 - f + δ - 30 * η ξ - η ξ by ring]
  exact g.round_down (g.target_exp h)

theorem want : 1 ≤ (build ξ f δ μ k J L).K :=
  Nat.floor_pos.mpr (one_le_rpow g.one (g.epos.le.trans (g.target_exp h)))

end Base

end LargeTransversals.Upper.Physical.Network.PlanChoice

end

section

/-! # Verification of all network budgets

The eligible count and both physical costs may be specified after the
choice of the six plan parameters. All rounding losses are absorbed by
the uniform scale estimate. -/

namespace LargeTransversals.Upper.Physical.Network.PlanChoice

open Finset

open Real Filter Search

variable {k J L n b eligible weight length : ℕ} {ξ f δ μ : ℝ}

namespace Base

variable (g : Base ξ k J L) (h : Domain ξ f δ μ)
include g h

local notation "P₀" => build ξ f δ μ k J L

theorem occurrences (bound : b ≤ k) :
    b * (P₀).u * (P₀).limit ≤ 2 ^ L := by
  have step : (b : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by
    rw [rpow_one]
    exact Nat.cast_le.mpr bound
  have cost : (b : ℝ) * (P₀).u * (P₀).limit ≤ (k : ℝ) ^ 3 := by
    calc
      _ ≤ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (f - δ + η ξ) * (k : ℝ) ^ (δ - μ) :=
        mul_le_mul (mul_le_mul step (g.u_hi h) (Nat.cast_nonneg _) (by positivity))
          (g.limit_hi f δ μ) (Nat.cast_nonneg _) (by positivity)
      _ ≤ (k : ℝ) ^ (3 : ℝ) := by
        rw [← rpow_add g.kpos,← rpow_add g.kpos]
        apply rpow_le_rpow_of_exponent_le g.one
        unfold η
        linarith [g.small,h.upper,h.mu]
      _ = _ := by norm_num
  have le : b * (P₀).u * (P₀).limit ≤ k ^ 3 := by exact_mod_cast cost
  exact le.trans ((Nat.pow_le_pow_right (Nat.cast_pos.mp g.kpos) (by decide : 3 ≤ 8)).trans g.volume)

theorem weight_bound (low : (k : ℝ) ^ (1 - 2 * η ξ) ≤ eligible)
    (cost : (weight : ℝ) ≤ (k : ℝ) ^ (1 + f + 12 * η ξ)) :
    400 * 64 ^ J * (P₀).d * L ^ 2 * weight ≤ eligible * (P₀).u ^ 2 := by
  have ep : η ξ + ξ / 4 + (1 + f + 12 * η ξ) ≤ 1 - 2 * η ξ + ((f - δ) + (f - δ)) := by
    unfold η
    linarith [g.pos,h.slack]
  have lowU : (k : ℝ) ^ (f - δ) ≤ (P₀).u := Nat.le_ceil _
  have bound : ((400 * 64 ^ J * L ^ 2 : ℕ) : ℝ) * (P₀).d * weight ≤
      (eligible : ℝ) * ((P₀).u : ℝ) ^ 2 := by
    calc
      _ ≤ (k : ℝ) ^ (η ξ) * (k : ℝ) ^ (ξ / 4) * (k : ℝ) ^ (1 + f + 12 * η ξ) :=
        mul_le_mul (mul_le_mul g.coefficient (g.d_hi h) (Nat.cast_nonneg _) (by positivity))
          cost (Nat.cast_nonneg _) (by positivity)
      _ ≤ (k : ℝ) ^ (1 - 2 * η ξ) * ((k : ℝ) ^ (f - δ) * (k : ℝ) ^ (f - δ)) := by
        rw [← rpow_add g.kpos,← rpow_add g.kpos,← rpow_add g.kpos,← rpow_add g.kpos]
        exact rpow_le_rpow_of_exponent_le g.one ep
      _ ≤ _ := by
        rw [← sq]
        exact mul_le_mul low (pow_le_pow_left₀ (by positivity) lowU 2) (by positivity)
          (Nat.cast_nonneg _)
  rw [show 400 * 64 ^ J * (P₀).d * L ^ 2 = 400 * 64 ^ J * L ^ 2 * (P₀).d by ring]
  exact_mod_cast bound

theorem temporary : (P₀).u * (P₀).step ^ (J + 1) ≤ (P₀).M := by
  have step : (((P₀).step ^ (J + 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ (η ξ) := g.steps
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  calc
    _ ≤ (k : ℝ) ^ (f - δ + η ξ) * (k : ℝ) ^ (η ξ) :=
      mul_le_mul (g.u_hi h) step (Nat.cast_nonneg _) (by positivity)
    _ ≤ (k : ℝ) ^ (f - δ + 14 * η ξ) := by
      rw [← rpow_add g.kpos]
      exact rpow_le_rpow_of_exponent_le g.one (by linarith [g.epos])
    _ ≤ _ := Nat.le_ceil _

theorem cheap : 4 * (P₀).u + 1 ≤ (P₀).M := by
  have pos : 1 ≤ (P₀).u := (Nat.one_le_pow _ _ g.log_pos).trans (g.scale h)
  have step : 8 ≤ (P₀).step := by unfold Plan.step; omega
  have amp : 8 ≤ (P₀).step ^ (J + 1) :=
    step.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  exact le_trans (show _ ≤ (P₀).u * 8 by omega)
    ((Nat.mul_le_mul_left _ amp).trans (g.temporary h))

theorem whole (size : (length : ℝ) ≤ (k : ℝ) ^ ((f - μ) + 11 * η ξ)) :
    length + 1 ≤ (P₀).M * (P₀).limit := by
  have below : 1 ≤ (k : ℝ) ^ ((f - μ) + 11 * η ξ) :=
    one_le_rpow g.one (by linarith [g.packet_power h,g.epos,g.cost_exp h])
  have hi : (length : ℝ) + 1 ≤ ((P₀).M : ℝ) * (P₀).limit := by
    calc
      _ ≤ 2 * (k : ℝ) ^ ((f - μ) + 11 * η ξ) := by linarith
      _ ≤ (k : ℝ) ^ (η ξ) * (k : ℝ) ^ ((f - μ) + 11 * η ξ) :=
        mul_le_mul_of_nonneg_right g.two (by positivity)
      _ ≤ (k : ℝ) ^ (f - δ + 14 * η ξ) * (k : ℝ) ^ (δ - μ - η ξ) := by
        rw [← rpow_add g.kpos,← rpow_add g.kpos]
        exact rpow_le_rpow_of_exponent_le g.one (by linarith [g.epos])
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (g.limit_lo h) (by positivity) (Nat.cast_nonneg _)
  exact_mod_cast hi

theorem enough (low : (k : ℝ) ^ (1 - 2 * η ξ) ≤ eligible) :
    8 * (P₀).K * (P₀).M ≤ eligible := by
  have eight : (8 : ℝ) ≤ (k : ℝ) ^ (η ξ) := by exact_mod_cast g.fixed (n := 8) (by decide)
  have hi : 8 * ((P₀).K : ℝ) * (P₀).M ≤ eligible := by
    calc
      _ ≤ (k : ℝ) ^ (η ξ) * (k : ℝ) ^ (1 - f + δ - 30 * η ξ) *
          (k : ℝ) ^ (f - δ + 15 * η ξ) :=
        mul_le_mul (mul_le_mul eight (g.K_hi δ f μ) (Nat.cast_nonneg _) (by positivity))
          (g.M_hi h) (Nat.cast_nonneg _) (by positivity)
      _ ≤ (k : ℝ) ^ (1 - 2 * η ξ) := by
        rw [← rpow_add g.kpos,← rpow_add g.kpos]
        exact rpow_le_rpow_of_exponent_le g.one (by linarith [g.epos])
      _ ≤ _ := low
  exact_mod_cast hi

theorem fits (size : n ≤ k ^ 3) (bound : b ≤ k)
    (low : (k : ℝ) ^ (1 - 2 * η ξ) ≤ eligible)
    (cost : (weight : ℝ) ≤ (k : ℝ) ^ (1 + f + 12 * η ξ))
    (short : (length : ℝ) ≤ (k : ℝ) ^ ((f - μ) + 11 * η ξ)) :
    (P₀).Fits n b eligible weight length where
  log := g.log
  scale := g.scale h
  packet := g.packet h
  want := g.want h
  volume := g.volume_bound size
  occurrences := g.occurrences h bound
  weightBound := g.weight_bound h low cost
  temporary := g.temporary h
  cheap := g.cheap h
  whole := g.whole h short
  enough := g.enough h low

end Base

end LargeTransversals.Upper.Physical.Network.PlanChoice

end

section

/-! # A network plan valid throughout the physical grouping step

Only the outermost margin controls the threshold in `k`. In particular
the grouping parameters can be chosen after the variable exponents and
before specifying any of the five size inputs. -/

namespace LargeTransversals.Upper.Physical.Network

open Finset

open Real Filter Search

open PlanChoice

/-- Choose a network plan with enough leaves and sufficiently small
groups and budget. All the hypotheses of the finite construction are
available simultaneously for every admissible set of integer sizes. -/
theorem exists_plan (ξ : ℝ) (hξ : 0 < ξ) (sξ : ξ ≤ 1 / 1000) :
    ∀ᶠ k : ℕ in atTop, ∀ f δ μ : ℝ,
      0 ≤ μ → α₀ ξ ≤ δ - μ → ξ ≤ f - 2 * δ → f ≤ 4 / 7 →
      ∃ P : Plan,
        (k : ℝ) ^ (1 - f + δ - 31 * η ξ) ≤ P.K ∧
        (P.K : ℝ) ≤ (k : ℝ) ^ (1 - f + δ - 30 * η ξ) ∧
        (P.limit : ℝ) ≤ (k : ℝ) ^ (δ - μ) ∧
        (P.M : ℝ) ≤ (k : ℝ) ^ (f - δ + 15 * η ξ) ∧
        ∀ n b eligible weight length : ℕ,
          n ≤ k ^ 3 → b ≤ k →
          (k : ℝ) ^ (1 - 2 * η ξ) ≤ eligible →
          (weight : ℝ) ≤ (k : ℝ) ^ (1 + f + 12 * η ξ) →
          (length : ℝ) ≤ (k : ℝ) ^ ((f - μ) + 11 * η ξ) →
          P.Fits n b eligible weight length := by
  obtain ⟨J,avail⟩ := eventual_base hξ sξ
  filter_upwards [avail] with k g f δ μ hm ha hs hf
  have h : Domain ξ f δ μ := ⟨hm,ha,hs,hf⟩
  exact ⟨build ξ f δ μ k J (scale k),g.K_lo h,g.K_hi δ f μ,g.limit_hi f δ μ,g.M_hi h,
    fun _ _ _ _ _ => g.fits h⟩

end LargeTransversals.Upper.Physical.Network

end
