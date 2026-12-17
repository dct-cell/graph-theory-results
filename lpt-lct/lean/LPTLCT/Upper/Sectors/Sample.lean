module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Search.RamseyScene
public import Mathlib.Tactic.FieldSimp

@[expose] public section

section

noncomputable section

/-!
# Reserving parents in a single earlier group

The set of possible gates may already have been thinned. The mass hypothesis
is on that set. Each retained gate has a list from a single group. The group
may depend on the gate. There is one reservation for all the lists.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Search

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {m : ℕ}

/-- Input to the two-stage reservation. The lower bound on the number of
incidences allows for losses incurred before the reservation. -/
structure Data (ξ : ℝ) (k Δ : ℕ) (G : Finset V) (P : V → Finset (Fin m))
    (g : Fin m → ι) : Prop where
  pos : 0 < m
  rows : m ≤ k^3
  upper : (G.card : ℝ) ≤ (k : ℝ)^(2 - ξ + η ξ)
  degree : ∀ y ∈ G, (P y).card = Δ
  mass : (m : ℝ) * (k : ℝ)^(1 - η ξ/3) ≤ (Δ : ℝ) * G.card
  groups : ((univ.image g).card : ℝ) * (k : ℝ)^(1 - 100 * η ξ) ≤ m

/-- The selected rows have small total charge. Every retained gate receives
many options in one earlier group. -/
structure Reserved (ξ : ℝ) (k : ℕ) (G : Finset V) (P : V → Finset (Fin m))
    (g : Fin m → ι) (w : Fin m → ℝ) where
  sample : Finset (Fin m)
  keep : Finset V
  options : V → Finset (Fin m)
  sub : keep ⊆ G
  size : (sample.card : ℝ) * k ≤ (G.card : ℝ) * (k : ℝ)^(η ξ)
  cost : (∑ i ∈ sample, w i) * m * k ≤ (∑ i, w i) * G.card * (k : ℝ)^(η ξ)
  gates : (G.card : ℝ) ≤ (k : ℝ)^(η ξ/64) * keep.card
  source : ∀ y ∈ keep, options y ⊆ P y
  chosen : ∀ y ∈ keep, options y ⊆ sample
  same : ∀ y ∈ keep, ∀ i ∈ options y, ∀ j ∈ options y, g i = g j
  supply : ∀ y ∈ keep, (logK k)^2 ≤ (options y).card
  many : ∀ y ∈ keep, (k : ℝ)^(η ξ/100) ≤ (options y).card

end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# A common dyadic range of parent multiplicities

For each gate, classify its parents by the logarithm of the number of
parents in their group. Pigeonhole first at the gate and then across
gates. The logarithmic losses are charged separately.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Search

variable {V ι : Type*} {m Δ : ℕ}

/-- The largest fiber has at least the average size. -/
private theorem largest {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x < logK m) :
    ∃ r : ℕ, r < logK m ∧ S.card ≤ logK m * (S.filter fun x => f x = r).card := by
  let t := range (logK m)
  have ht : t.Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  let w (r : ℕ) := (S.filter fun x => f x = r).card
  obtain ⟨r, hr, hmax⟩ := exists_max_image t w ht
  refine ⟨r, mem_range.mp hr, ?_⟩
  have maps : Set.MapsTo f ↑S ↑t := fun x hx => mem_range.mpr (hf x hx)
  calc
    S.card = ∑ i ∈ t, w i := card_eq_sum_card_fiberwise maps
    _ ≤ t.card • w r := sum_le_card_nsmul _ _ _ hmax
    _ = _ := by rw [smul_eq_mul, card_range]

variable [DecidableEq ι]

/-- Groups contributing between q and 2q parents account for a logarithmic
fraction of all parents at each retained gate. -/
structure Binned (Δ : ℕ) (G : Finset V) (P : V → Finset (Fin m)) (g : Fin m → ι) where
  keep : Finset V
  sub : keep ⊆ G
  many : G.card ≤ logK m * keep.card
  q : ℕ
  pos : 0 < q
  groups : V → Finset ι
  within : ∀ y, groups y ⊆ univ.image g
  mass : ∀ y ∈ keep, Δ ≤ logK m * ((groups y).card * (2*q))
  supply : ∀ y ∈ keep, ∀ a ∈ groups y, q ≤ ((P y).filter fun i => g i = a).card

theorem bin (G : Finset V) (P : V → Finset (Fin m)) (g : Fin m → ι)
    (degree : ∀ y ∈ G, (P y).card = Δ) : Nonempty (Binned Δ G P g) := by
  let f (y : V) (a : ι) := ((P y).filter fun j => g j = a).card
  let d (y : V) (i : Fin m) := Nat.log 2 (f y (g i))
  have less (y : V) (i : Fin m) (_ : i ∈ P y) : d y i < logK m := by
    apply Nat.lt_succ_of_le
    apply Nat.log_mono_right
    exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  choose r hr heavy using fun y => largest (P y) (d y) (less y)
  obtain ⟨s, _, hs⟩ := largest G r (fun y _ => hr y)
  let A (y : V) := (P y).filter fun i => d y i = r y
  let keep := G.filter fun y => r y = s
  have piece (y : V) (hy : y ∈ keep) (a : ι) (ha : a ∈ (A y).image g) :
      2^s ≤ f y a ∧ f y a < 2*2^s := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have hv : i ∈ (P y).filter (fun j => g j = g i) :=
      mem_filter.mpr ⟨(mem_filter.mp hi).1, rfl⟩
    have hp : (f y (g i)) ≠ 0 := card_ne_zero.mpr ⟨i, hv⟩
    have he : Nat.log 2 (f y (g i)) = s := (mem_filter.mp hi).2.trans (mem_filter.mp hy).2
    rw [← he, mul_comm 2, ← Nat.pow_succ]
    exact ⟨Nat.pow_log_le_self _ hp, Nat.lt_pow_succ_log_self (by decide) _⟩
  refine ⟨⟨keep, filter_subset _ _, hs, 2^s, by positivity, fun y => (A y).image g,
    fun _ => image_mono g (subset_univ _), ?_, fun y hy a ha => (piece y hy a ha).1⟩⟩
  intro y hy
  have count (a) (ha : a ∈ (A y).image g) :
      ((A y).filter fun j => g j = a).card ≤ 2*2^s := by
    have sub : A y ⊆ P y := filter_subset _ _
    apply le_trans _ (piece y hy a ha).2.le
    exact card_le_card (filter_subset_filter _ sub)
  rw [← degree y (mem_filter.mp hy).1]
  refine (heavy y).trans (Nat.mul_le_mul_left _ ?_)
  calc
    (A y).card = ∑ a ∈ (A y).image g, ((A y).filter fun j => g j = a).card :=
      card_eq_sum_card_image _ _
    _ ≤ ((A y).image g).card • (2*2^s) := sum_le_card_nsmul _ _ _ count
    _ = _ := smul_eq_mul _ _

end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# Sampling with one cost function

The requested rate may exceed one. In that case all elements are selected.
The minimum target is then bounded by the original size of each test set.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Real Search

variable {ι : Type*} [DecidableEq ι] {W : Finset ι} {ρ h b : ℝ}

private theorem sum_quotient {α : Type*} (W : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ x ∈ W, f x / d) = (∑ x ∈ W, f x) / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem chooseWithCost (F : Finset (Finset ι))
    (lo : 0 < ρ) (target : b ≤ h/2)
    (sets : ∀ S ∈ F, S ⊆ W) (large : ∀ S ∈ F, h ≤ ρ * S.card)
    (enough : ∀ S ∈ F, b ≤ S.card) (few : 4 * (F.card : ℝ) < exp (h/12))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ U ⊆ W, (∑ i ∈ U, w i) ≤ 2 * ρ * ∑ i ∈ W, w i ∧
      ∀ S ∈ F, b ≤ ((U ∩ S).card : ℝ) := by
  have hw' : 0 ≤ ∑ i ∈ W, w i := sum_nonneg fun i _ => hw i
  rcases le_total 1 ρ with capped | hi
  · refine ⟨W, Subset.rfl, le_mul_of_one_le_left hw' (by linarith), fun S hS => ?_⟩
    rw [inter_eq_right.mpr (sets S hS)]
    exact enough S hS
  let d := 2 * ρ * ∑ i ∈ W, w i
  have hd : 0 ≤ d := by unfold d; positivity
  have cost : ρ * (∑ i ∈ W, w i / d) ≤ 1/2 := by
    rw [sum_quotient, ← mul_div_assoc]
    calc
      _ = d / d / 2 := by unfold d; ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_one_of_le₀ le_rfl hd) (by norm_num)
  obtain ⟨U, sub, cheap, many⟩ := Parents.sample_charged F lo.le hi sets large few
    (fun i => w i / d) (fun i => div_nonneg (hw i) hd) cost
  refine ⟨U, sub, ?_, fun S hS =>
    target.trans ((div_le_div_of_nonneg_right (large S hS) (by norm_num)).trans (many S hS))⟩
  rcases hd.eq_or_lt with zero | pos
  · refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)).trans ?_
    change _ ≤ d
    have hle : (∑ i ∈ W, w i) ≤ 0 :=
      le_of_mul_le_mul_left (a := 2 * ρ) (by rw [mul_zero]; exact zero.ge) (by positivity)
    exact hle.trans hd
  · rw [sum_quotient] at cheap
    exact (div_le_one pos).mp cheap.le

/-- One normalized cost controls both the total number and the combined
weight of the chosen rows, including when all individual weights vanish. -/
theorem normalizeCost {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ 2 * m ∧
      ∀ U : Finset (Fin m), (U.card : ℝ) ≤ ∑ i ∈ U, f i ∧
        (∑ i ∈ U, w i) * m ≤ (∑ i, w i) * ∑ i ∈ U, f i := by
  let d := ∑ i, w i
  have hd : 0 ≤ d := sum_nonneg fun i _ => hw i
  let f (i : Fin m) := 1 + w i * m / d
  have formula (U : Finset (Fin m)) :
      (∑ i ∈ U, f i) = U.card + (∑ i ∈ U, w i) * m / d := by
    unfold f
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_quotient, ← sum_mul]
  refine ⟨f, fun i => add_nonneg zero_le_one (div_nonneg
    (mul_nonneg (hw i) (Nat.cast_nonneg _)) hd), ?_, fun U => ?_⟩
  · rw [formula, card_univ, Fintype.card_fin]
    have hle : d / d ≤ 1 := div_le_one_of_le₀ le_rfl hd
    calc
      _ = (m : ℝ) + d / d * m := by unfold d; ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) m)]
  · rw [formula]
    have hnn : 0 ≤ ∑ i ∈ U, w i := sum_nonneg fun i _ => hw i
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    change _ ≤ d * _
    rcases hd.eq_or_lt with zero | pos
    · have hle : (∑ i ∈ U, w i) ≤ 0 := (sum_le_univ_sum_of_nonneg hw).trans zero.ge
      rw [← zero, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
    · rw [mul_add, mul_div_cancel₀ _ pos.ne']
      exact le_add_of_nonneg_left (by positivity)

end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# Two-stage selection

First select groups with cost equal to the sum of their parent costs.
Choose one selected supplying group per gate. In the union of selected
groups, sample individual parents. The common group size parameter
cancels from the product of the two rates.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Real Search

variable {V ι : Type*} [DecidableEq ι] {m Δ : ℕ} {G : Finset V}
    {P : V → Finset (Fin m)} {g : Fin m → ι} {h : ℝ}

private theorem cost_of_groups (g : Fin m → ι) (w : Fin m → ℝ) (U : Finset ι) :
    (∑ a ∈ U, ∑ i with g i = a, w i) = ∑ i with g i ∈ U, w i := by
  let W := univ.filter fun i => g i ∈ U
  have eq (a) (ha : a ∈ U) :
      (W.filter fun i => g i = a) = (univ.filter fun i => g i = a) := by
    ext i
    simp only [W, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun he => he.symm ▸ ha)
  calc
    _ = ∑ a ∈ U, ∑ i ∈ W with g i = a, w i := by
      refine sum_congr rfl fun a ha => ?_
      rw [eq a ha]
    _ = _ := sum_fiberwise_of_maps_to (g := g)
      (s := W) (fun _ hi => (mem_filter.mp hi).2) _

namespace Binned

variable (B : Binned Δ G P g)

private theorem few_images {α : Type*} [DecidableEq α] (f : V → α)
    (few : 4 * (G.card : ℝ) < exp (h/12)) :
    4 * ((B.keep.image f).card : ℝ) < exp (h/12) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card B.sub))) (by norm_num)) few

/-- The first choice reserves all parents in the chosen groups. -/
theorem selectGroups (hm : 0 < m) (hΔ : 0 < Δ) (hh : 2 ≤ h)
    (few : 4 * (G.card : ℝ) < exp (h/12)) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (W : Finset (Fin m)) (r : V → ι),
      (∑ i ∈ W, w i) * Δ ≤ 4 * h * logK m * B.q * ∑ i, w i ∧
        ∀ y ∈ B.keep, ((P y).filter fun i => g i = r y) ⊆ W ∧
          B.q ≤ ((P y).filter fun i => g i = r y).card := by
  let ρ := 2 * h * logK m * B.q / Δ
  let F := B.keep.image B.groups
  let a (c : ι) := ∑ i with g i = c, w i
  have hd : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hp : 0 < h := by linarith
  have hq := B.pos
  have hL : 0 < logK m := Nat.succ_pos _
  have hr : 0 < ρ := by unfold ρ; positivity
  have sets (S) (hs : S ∈ F) : S ⊆ univ.image g := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hs
    exact B.within y
  have large (S) (hs : S ∈ F) : h ≤ ρ * S.card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    have hl : (Δ : ℝ) ≤ (logK m : ℝ) * ((B.groups y).card * (2 * (B.q : ℝ))) := by
      exact_mod_cast B.mass y hy
    unfold ρ
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    exact (mul_le_mul_of_nonneg_left hl hp.le).trans_eq (by ring)
  have enough (S) (hs : S ∈ F) : (1 : ℝ) ≤ S.card := by
    have pos : 0 < (S.card : ℝ) := pos_of_mul_pos_right (hp.trans_le (large S hs)) hr.le
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos.mp pos))
  obtain ⟨U, _, cheap, hits⟩ := chooseWithCost F hr (show 1 ≤ h/2 by linarith)
    sets large enough (B.few_images _ few) a (fun _ => sum_nonneg fun i _ => hw i)
  have hit (y) (hy : y ∈ B.keep) : ∃ c : ι, c ∈ U ∧ c ∈ B.groups y := by
    have h1 := hits (B.groups y) (mem_image_of_mem _ hy)
    have h2 : 1 ≤ (U ∩ B.groups y).card := by exact_mod_cast h1
    obtain ⟨c, hc⟩ := card_pos.mp (Nat.succ_le_iff.mp h2)
    exact ⟨c, mem_inter.mp hc⟩
  let : Nonempty ι := ⟨g ⟨0, hm⟩⟩
  choose! r selected used using hit
  refine ⟨univ.filter fun i => g i ∈ U, r, ?_, fun y hy =>
    ⟨?_, B.supply y hy (r y) (used y hy)⟩⟩
  · unfold a at cheap
    rw [cost_of_groups, sum_fiberwise_of_maps_to (g := g)
      (fun i hi => mem_image_of_mem g hi)] at cheap
    refine (mul_le_mul_of_nonneg_right cheap hd.le).trans_eq ?_
    unfold ρ
    field_simp
    ring
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.symm ▸ selected y hy⟩

/-- The second choice thins individual parents in the selected groups.
The bound no longer involves the common dyadic multiplicity. -/
theorem selectRows (hm : 0 < m) (hΔ : 0 < Δ) (hh : 2 ≤ h)
    (hq : h ≤ B.q) (few : 4 * (G.card : ℝ) < exp (h/12))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (U : Finset (Fin m)) (r : V → ι),
      (∑ i ∈ U, w i) * Δ ≤ 8 * h^2 * logK m * ∑ i, w i ∧
        ∀ y ∈ B.keep, h/2 ≤ ((U ∩ ((P y).filter fun i => g i = r y)).card : ℝ) := by
  obtain ⟨W, r, cost, slots⟩ := B.selectGroups hm hΔ hh few w hw
  let A (y : V) := (P y).filter fun i => g i = r y
  let F := B.keep.image A
  have hp : 0 < h := by linarith
  have hd : 0 < (B.q : ℝ) := hp.trans_le hq
  have sub (S) (hs : S ∈ F) : S ⊆ W := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact (slots y hy).1
  have big (S) (hs : S ∈ F) : (B.q : ℝ) ≤ S.card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact Nat.cast_le.mpr (slots y hy).2
  have large (S) (hs : S ∈ F) : h ≤ h / B.q * S.card := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (big S hs) hp.le)
  have enough (S) (hs : S ∈ F) : h/2 ≤ S.card := by linarith [big S hs]
  obtain ⟨U, _, cheap, hits⟩ := chooseWithCost F (div_pos hp hd)
    (show h/2 ≤ h/2 by rfl) sub large enough (B.few_images _ few) w hw
  refine ⟨U, r, ?_, fun y hy => hits (A y) (mem_image_of_mem _ hy)⟩
  calc
    _ ≤ (2 * (h / B.q) * ∑ i ∈ W, w i) * Δ :=
      mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg _)
    _ = 2 * (h / B.q) * ((∑ i ∈ W, w i) * Δ) := mul_assoc _ _ _
    _ ≤ 2 * (h / B.q) * (4 * h * logK m * B.q * ∑ i, w i) :=
      mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by field_simp; ring

end Binned
end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# Uniform estimates for grouped sampling

The threshold depends on the slack alone. In particular neither the
number of groups nor the dyadic parent multiplicity must be supplied
before the threshold is chosen.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Real Filter Search

variable {V ι : Type*} [DecidableEq ι] {m k Δ : ℕ} {G : Finset V}
    {P : V → Finset (Fin m)} {g : Fin m → ι} {ξ : ℝ}

def expectation (ξ : ℝ) (k : ℕ) : ℝ := (k : ℝ)^(η ξ/32)

structure Scale (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  big : 1 < (k : ℝ)
  slack : 16 ≤ (k : ℝ)^(η ξ/128)
  logs : ∀ z : ℕ, z ≤ k^3 → (logK z : ℝ) ≤ (k : ℝ)^(η ξ/128)
  tests : 2 * ((k : ℝ)^15 + 1) < exp (expectation ξ k / 12)

theorem eventually_scale (lo : 0 < ξ) (hi : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Scale ξ k := by
  have hη : 0 < η ξ := by unfold η; positivity
  have lt : 0 < η ξ/128 := by positivity
  obtain ⟨k₀, hk₀⟩ := Physical.Sampling.polynomial_tests (η ξ/16) (by positivity)
  filter_upwards [eventually_ge_atTop k₀, Parents.eventually_power lt 16,
    Parents.eventually_log lt] with k hk h16 hlog
  obtain ⟨hk2, _, ht⟩ := hk₀ k hk
  have h1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k from hk2)
  rw [show η ξ/16/2 = η ξ/32 by ring] at ht
  exact ⟨lo, hi, h1, h16, hlog, ht⟩

namespace Scale

variable (s : Scale ξ k)

include s

theorem eta_pos : 0 < η ξ := by unfold η; exact div_pos s.pos (by norm_num)

theorem two : 2 ≤ expectation ξ k :=
  (show 2 ≤ (k : ℝ)^(η ξ/128) by linarith [s.slack]).trans
    (rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos]))

theorem gate_factor (hm : m ≤ k^3) : (logK m : ℝ) ≤ (k : ℝ)^(η ξ/64) :=
  (s.logs m hm).trans (rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos]))

theorem many : (k : ℝ)^(η ξ/100) ≤ expectation ξ k/2 := by
  have hp := zero_lt_one.trans s.big
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ (k : ℝ)^(η ξ/100) * (k : ℝ)^(η ξ/128) :=
      mul_le_mul_of_nonneg_left (by linarith [s.slack]) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos])

theorem supply : (((logK k)^2 : ℕ) : ℝ) ≤ expectation ξ k/2 := by
  have hk : 0 < k := Nat.cast_pos.mp (zero_lt_one.trans s.big)
  have hk3 : k ≤ k^3 := by simpa using (Nat.pow_le_pow_right hk (by decide : 1 ≤ 3))
  have hp := zero_lt_one.trans s.big
  have hL := s.logs k hk3
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [Nat.cast_pow, sq]
  calc
    _ ≤ ((k : ℝ)^(η ξ/128) * (k : ℝ)^(η ξ/128)) * (k : ℝ)^(η ξ/128) :=
      mul_le_mul (mul_le_mul hL hL (by positivity) (by positivity))
        (by linarith [s.slack]) (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp, ← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos])

variable (d : Data ξ k Δ G P g)
include d

theorem few : 4 * (G.card : ℝ) < exp (expectation ξ k / 12) := by
  have hp := zero_lt_one.trans s.big
  have upper : (G.card : ℝ) ≤ (k : ℝ)^3 := by
    refine d.upper.trans ?_
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le s.big.le
    norm_num
    unfold η
    linarith [s.pos]
  have twice : 2 * (G.card : ℝ) ≤ (k : ℝ)^15 := by
    calc
      _ ≤ (k : ℝ) * (k : ℝ)^3 := by
        have h2 : (2 : ℝ) ≤ k := by
          have h1 : 1 < k := by exact_mod_cast s.big
          exact_mod_cast (show 2 ≤ k from h1)
        exact mul_le_mul h2 upper (by positivity) (by positivity)
      _ = (k : ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.big.le (by decide)
  linarith [s.tests]

theorem positive : 0 < Δ ∧ 0 < G.card := by
  have hp := zero_lt_one.trans s.big
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr d.pos
  have hm' : 0 < (Δ : ℝ) * G.card := lt_of_lt_of_le (by positivity) d.mass
  exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_left hm' (Nat.cast_nonneg _)),
    Nat.cast_pos.mp (pos_of_mul_pos_right hm' (Nat.cast_nonneg _))⟩

/-- Even the largest possible family of earlier groups has few enough
members for the supplying groups at each retained gate to be large. -/
theorem groups_budget :
    2 * (logK m : ℝ) * expectation ξ k * G.card ≤
      (k : ℝ)^(1 - 100*η ξ) * (k : ℝ)^(1 - η ξ/3) := by
  have hp := zero_lt_one.trans s.big
  unfold expectation
  calc
    _ ≤ (k : ℝ)^(η ξ/128) * (k : ℝ)^(η ξ/128) *
        (k : ℝ)^(η ξ/32) * (k : ℝ)^(2 - ξ + η ξ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [s.slack]) (s.logs m d.rows) (by positivity)
          (by positivity)) (by positivity)) d.upper (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [← rpow_add hp]
      apply rpow_le_rpow_of_exponent_le s.big.le
      unfold η
      linarith [s.pos]

theorem bin_size (B : Binned Δ G P g) : expectation ξ k ≤ B.q := by
  have hG := (s.positive d).2
  have hK : 0 < B.keep.card := pos_of_mul_pos_right (hG.trans_le B.many) (Nat.zero_le _)
  obtain ⟨y, hy⟩ := card_pos.mp hK
  let r := (univ.image g).card
  have hr : 0 < (r : ℝ) := by
    let i : Fin m := ⟨0, d.pos⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨g i, mem_image_of_mem g (mem_univ _)⟩)
  have hL : 0 < logK m := Nat.succ_pos _
  have count : (Δ : ℝ) ≤ (logK m : ℝ) * ((r : ℝ) * (2 * (B.q : ℝ))) := by
    have upper : Δ ≤ logK m * (r * (2 * B.q)) :=
      (B.mass y hy).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (card_le_card (B.within y))))
    exact_mod_cast upper
  apply le_of_mul_le_mul_left (a := 2 * (logK m : ℝ) * r * G.card) _ (by positivity)
  calc
    _ = (r : ℝ) * (2 * logK m * expectation ξ k * G.card) := by ring
    _ ≤ (r : ℝ) * ((k : ℝ)^(1 - 100*η ξ) * (k : ℝ)^(1 - η ξ/3)) :=
      mul_le_mul_of_nonneg_left (s.groups_budget d) hr.le
    _ = ((r : ℝ) * (k : ℝ)^(1 - 100*η ξ)) * (k : ℝ)^(1 - η ξ/3) := (mul_assoc _ _ _).symm
    _ ≤ (m : ℝ) * (k : ℝ)^(1 - η ξ/3) :=
      mul_le_mul_of_nonneg_right d.groups (by positivity)
    _ ≤ (Δ : ℝ) * G.card := d.mass
    _ ≤ ((logK m : ℝ) * ((r : ℝ) * (2 * (B.q : ℝ)))) * G.card :=
      mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _)
    _ = _ := by ring

theorem charge :
    16 * (expectation ξ k)^2 * (logK m : ℝ) * m * k ≤
      (Δ : ℝ) * G.card * (k : ℝ)^(η ξ) := by
  have hp := zero_lt_one.trans s.big
  unfold expectation
  rw [sq]
  calc
    _ ≤ (k : ℝ)^(η ξ/128) * ((k : ℝ)^(η ξ/32) * (k : ℝ)^(η ξ/32)) *
        (k : ℝ)^(η ξ/128) * m * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right s.slack (by positivity))
          (s.logs m d.rows) (by positivity) (by positivity)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = (m : ℝ) * ((k : ℝ)^(η ξ/128) * ((k : ℝ)^(η ξ/32) * (k : ℝ)^(η ξ/32)) *
        (k : ℝ)^(η ξ/128) * (k : ℝ)^(1 : ℝ)) := by rw [rpow_one]; ring
    _ ≤ (m : ℝ) * ((k : ℝ)^(1 - η ξ/3) * (k : ℝ)^(η ξ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos])
    _ = (m : ℝ) * (k : ℝ)^(1 - η ξ/3) * (k : ℝ)^(η ξ) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right d.mass (by positivity)

end Scale
end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# Reservation theorem for a new generation

The two random choices are common to all gates. The result provides
a single set of reserved parents, with options from one earlier group
at each retained gate, and simultaneous size and charge bounds.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Filter Search

variable {V ι : Type*} [DecidableEq ι] {m k Δ : ℕ} {G : Finset V}
    {P : V → Finset (Fin m)} {g : Fin m → ι} {ξ : ℝ}

/-- All thresholds are independent of the supplied incidence system and of
the individual parent weights. -/
theorem Scale.reserve (s : Scale ξ k) (d : Data ξ k Δ G P g)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) : Nonempty (Reserved ξ k G P g w) := by
  obtain ⟨B⟩ := bin G P g d.degree
  obtain ⟨f, hf, total, charge⟩ := normalizeCost w hw
  obtain ⟨U, r, cheap, hits⟩ := B.selectRows d.pos (s.positive d).1 s.two
    (s.bin_size d B) (s.few d) f hf
  have hd : 0 < (Δ : ℝ) := Nat.cast_pos.mpr (s.positive d).1
  have pay : (∑ i ∈ U, f i) * k ≤ (G.card : ℝ) * (k : ℝ)^(η ξ) := by
    apply le_of_mul_le_mul_right _ hd
    calc
      _ = ((∑ i ∈ U, f i) * Δ) * k := by ring
      _ ≤ (8 * (expectation ξ k)^2 * logK m * ∑ i, f i) * k :=
        mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg _)
      _ ≤ (8 * (expectation ξ k)^2 * logK m * (2 * m)) * k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (by positivity))
          (Nat.cast_nonneg _)
      _ = 16 * (expectation ξ k)^2 * logK m * m * k := by ring
      _ ≤ (Δ : ℝ) * G.card * (k : ℝ)^(η ξ) := s.charge d
      _ = _ := by ring
  let options (y : V) := U ∩ ((P y).filter fun i => g i = r y)
  refine ⟨⟨U, B.keep, options, B.sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (charge U).1 (Nat.cast_nonneg _)).trans pay
  · calc
      _ ≤ ((∑ i, w i) * ∑ i ∈ U, f i) * k :=
        mul_le_mul_of_nonneg_right (charge U).2 (Nat.cast_nonneg _)
      _ = (∑ i, w i) * ((∑ i ∈ U, f i) * k) := mul_assoc _ _ _
      _ ≤ (∑ i, w i) * ((G.card : ℝ) * (k : ℝ)^(η ξ)) :=
        mul_le_mul_of_nonneg_left pay (sum_nonneg fun i _ => hw i)
      _ = _ := (mul_assoc _ _ _).symm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.gate_factor d.rows)
      (Nat.cast_nonneg _))
    exact_mod_cast B.many
  · exact fun _ _ _ hi => (mem_filter.mp (mem_inter.mp hi).2).1
  · exact fun _ _ _ hi => (mem_inter.mp hi).1
  · exact fun _ _ _ hi _ hj => (mem_filter.mp (mem_inter.mp hi).2).2.trans
      (mem_filter.mp (mem_inter.mp hj).2).2.symm
  · exact fun y hy => Nat.cast_le.mp (s.supply.trans (hits y hy))
  · exact fun y hy => s.many.trans (hits y hy)

theorem eventually_reserve (lo : 0 < ξ) (hi : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ {V ι : Type*} [DecidableEq V] [DecidableEq ι]
      {m Δ : ℕ} {G : Finset V} {P : V → Finset (Fin m)} {g : Fin m → ι},
        Data ξ k Δ G P g → ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) →
          Nonempty (Reserved ξ k G P g w) := by
  filter_upwards [eventually_scale lo hi] with k s V ι _ _ m Δ G P g d w hw
  exact s.reserve d w hw

end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# The two costs of a reservation

An area pays for its vertices and for each basic block it meets.
The block fee includes the width needed for closure and a separate
cost of k for the number of affected blocks. Old blocks are not
charged a second time when estimating the whole protected set.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k m g : ℕ} {t : Track G P σ} {old : Finset V} {ξ : ℝ}

/-- One weight controls block closure and the number of dirty blocks. -/
def areaCharge (t : Track G P σ) (g k : ℕ) (area : Fin m → Finset V) (i : Fin m) : ℝ :=
  ((area i).card : ℝ) + ((g : ℝ) + k) * (Reserve.blocks t g (area i)).card

/-- The tracked part is enlarged to complete basic blocks. -/
def nextWall (t : Track G P σ) (g : ℕ) (old : Finset V)
    (area : Fin m → Finset V) (sample : Finset (Fin m)) : Finset V :=
  old ∪ Reserve.envelope t g (sample.biUnion area)

/-- The budget passed from one generation to the next. -/
structure WallBudget (ξ : ℝ) (k m : ℕ) (t : Track G P σ) (g : ℕ)
    (old : Finset V) : Prop where
  dirty : (Reserve.blocks t g old).card ≤ m
  size : (old.card : ℝ) ≤ (m : ℝ) * (k : ℝ)^(1 - ξ/8)

theorem WallBudget.empty (ξ : ℝ) (k m : ℕ) (t : Track G P σ) (g : ℕ) :
    WallBudget ξ k m t g ∅ := by
  constructor
  · rw [Reserve.blocks_empty, card_empty]
    exact Nat.zero_le _
  · rw [card_empty, Nat.cast_zero]
    positivity

theorem areaCharge_nonneg (t : Track G P σ) (g k : ℕ) (area : Fin m → Finset V)
    (i : Fin m) : 0 ≤ areaCharge t g k area i := by
  unfold areaCharge
  positivity

theorem areaCharge_sum (t : Track G P σ) (g k : ℕ) (area : Fin m → Finset V)
    (U : Finset (Fin m)) :
    (∑ i ∈ U, areaCharge t g k area i) = (∑ i ∈ U, ((area i).card : ℝ)) +
      ((g : ℝ) + k) * ∑ i ∈ U, ((Reserve.blocks t g (area i)).card : ℝ) := by
  simp only [areaCharge, sum_add_distrib, mul_sum]

theorem nextWall_cover {U : Finset (Fin m)} {i : Fin m} (hi : i ∈ U)
    (area : Fin m → Finset V) : area i ⊆ nextWall t g old area U :=
  (subset_biUnion_of_mem area hi).trans
    ((Reserve.subset_envelope _ _ _).trans subset_union_right)

theorem nextWall_extend (area : Fin m → Finset V) (U : Finset (Fin m)) :
    old ⊆ nextWall t g old area U := subset_union_left

theorem nextWall_sealed (ho : Reserve.Sealed t g old)
    (area : Fin m → Finset V) (U : Finset (Fin m)) :
    Reserve.Sealed t g (nextWall t g old area U) :=
  ho.union (Reserve.envelope_sealed _ _ _)

theorem nextWall_away {D : Finset V} {area : Fin m → Finset V} {U : Finset (Fin m)}
    (hp : Disjoint P D) (ho : Disjoint old D) (free : ∀ i ∈ U, Disjoint (area i) D) :
    Disjoint (nextWall t g old area U) D := by
  refine disjoint_union_left.mpr ⟨ho, Reserve.envelope_disjoint hp (disjoint_left.mpr ?_)⟩
  intro v hv hd
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (free i hi) h hd

/-- A single sampled charge pays simultaneously for both increments. -/
theorem nextWall_bill (t : Track G P σ) (old : Finset V) (hg : 0 < g)
    (k : ℕ) (area : Fin m → Finset V) (U : Finset (Fin m)) :
    ((nextWall t g old area U).card : ℝ) ≤ old.card + ∑ i ∈ U, areaCharge t g k area i ∧
    ((Reserve.blocks t g (nextWall t g old area U)).card : ℝ) * k ≤
      (Reserve.blocks t g old).card * (k : ℝ) + ∑ i ∈ U, areaCharge t g k area i := by
  have blocks : (Reserve.blocks t g (U.biUnion area)).card ≤
      ∑ i ∈ U, (Reserve.blocks t g (area i)).card := by
    rw [Reserve.blocks_biUnion]
    exact card_biUnion_le
  rw [areaCharge_sum]
  constructor
  · have bill : (nextWall t g old area U).card ≤
        old.card + ((∑ i ∈ U, (area i).card) + (g+k) *
          ∑ i ∈ U, (Reserve.blocks t g (area i)).card) := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Reserve.envelope_card t hg _).trans (Nat.add_le_add card_biUnion_le ?_)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) blocks
    exact_mod_cast bill
  · have bill : (Reserve.blocks t g (nextWall t g old area U)).card * k ≤
        (Reserve.blocks t g old).card * k + ((∑ i ∈ U, (area i).card) + (g+k) *
          ∑ i ∈ U, (Reserve.blocks t g (area i)).card) := by
      rw [nextWall, Reserve.blocks_union, Reserve.blocks_envelope]
      refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
      rw [Nat.add_mul]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.le_add_left _ _)) _
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) blocks
    exact_mod_cast bill

end LargeTransversals.Upper.Cube.Sampling

end

end

section

noncomputable section

/-!
# Pricing the complete family of old areas

The variable occupancy cap is inversely proportional to the block width.
This compensates for the price of completing each basic block. Vertices
of initial return tails are paid for by total area, with no individual
bound on the length of such a tail.
-/

namespace LargeTransversals.Upper.Cube.Sampling.Scale

open Finset SimpleGraph Real Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k m g Z C : ℕ} {ξ : ℝ}

variable (s : Scale ξ k)
include s

theorem absorb {x y : ℝ} (h : x + η ξ / 128 ≤ y) :
    16 * (k : ℝ)^x ≤ (k : ℝ)^y := by
  have hp := zero_lt_one.trans s.big
  refine (mul_le_mul_of_nonneg_right s.slack (rpow_pos_of_pos hp x).le).trans ?_
  rw [mul_comm, ← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le s.big.le h

/-- A coarse block costs its full width and an extra k. The latter term
controls the number of lost gates without dividing by a small width. -/
theorem block_price (hg : 0 < g)
    (lower : (k : ℝ) ≤ (g : ℝ) * (k : ℝ)^(η ξ))
    (upper : (g : ℝ) ≤ (k : ℝ)^(2 - ξ + η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(2 - ξ + 1000 * η ξ) / g⌉₊)
    (hC : (C : ℝ) ≤ (k : ℝ)^(η ξ)) :
    ((g : ℝ) + k) * ((Z : ℝ) + C) ≤ (k : ℝ)^(2 - ξ/2) := by
  have hp := zero_lt_one.trans s.big
  have he := s.eta_pos
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have h1 : (1 : ℝ) ≤ (k : ℝ)^(η ξ) := one_le_rpow s.big.le he.le
  have hleft : (g : ℝ) + k ≤ 2 * (k : ℝ)^(η ξ) * g := by
    linarith only [lower, mul_le_mul_of_nonneg_left h1 hg'.le]
  have hceil : (Z : ℝ) ≤ (k : ℝ)^(2 - ξ + 1000 * η ξ) / g + 1 :=
    (Nat.cast_le.mpr hZ).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : (g : ℝ) * (k : ℝ)^(η ξ) ≤ (k : ℝ)^(2 - ξ + 1000*η ξ) := by
    refine (mul_le_mul_of_nonneg_right upper (by positivity)).trans ?_
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le s.big.le (by linarith)
  have hcost : (g : ℝ) * ((Z : ℝ) + C) ≤ 3 * (k : ℝ)^(2 - ξ + 1000*η ξ) := by
    have hc : (Z : ℝ) + C ≤ (k : ℝ)^(2 - ξ + 1000 * η ξ) / g + 2 * (k : ℝ)^(η ξ) :=
      by linarith only [hceil, hC, h1]
    refine (mul_le_mul_of_nonneg_left hc hg'.le).trans ?_
    rw [mul_add, mul_div_cancel₀ _ hg'.ne']
    linarith only [hbase]
  calc
    _ ≤ (2 * (k : ℝ)^(η ξ) * g) * ((Z : ℝ) + C) :=
      mul_le_mul_of_nonneg_right hleft (by positivity)
    _ = 2 * (k : ℝ)^(η ξ) * ((g : ℝ) * ((Z : ℝ) + C)) := mul_assoc _ _ _
    _ ≤ 2 * (k : ℝ)^(η ξ) * (3 * (k : ℝ)^(2 - ξ + 1000 * η ξ)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = 6 * ((k : ℝ)^(η ξ) * (k : ℝ)^(2 - ξ + 1000 * η ξ)) := by ring
    _ ≤ 16 * (k : ℝ)^(η ξ + (2 - ξ + 1000 * η ξ)) := by
      rw [rpow_add hp (η ξ) (2 - ξ + 1000 * η ξ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := s.absorb (by unfold η; linarith [s.pos])

/-- The area and block sums can also be supplied separately. -/
theorem charge_of_total (area : Fin m → Finset V) (t : Track G P σ)
    (mlo : (k : ℝ)^(1 - η ξ) ≤ m)
    (n : (∑ i, ((area i).card : ℝ)) ≤ 5 * (k : ℝ)^(3 - ξ))
    (blocks : ((g : ℝ) + k) * (∑ i, ((Reserve.blocks t g (area i)).card : ℝ)) ≤
      (m : ℝ) * (k : ℝ)^(2 - ξ/2)) :
    (∑ i, areaCharge t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/3) := by
  have hp := zero_lt_one.trans s.big
  have base : (k : ℝ)^(3 - ξ) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mlo (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le s.big.le (by unfold η; linarith [s.pos])
  have room : 16 * (k : ℝ)^(2 - ξ/2) ≤ (k : ℝ)^(2 - ξ/3) :=
    s.absorb (by unfold η; linarith [s.pos])
  rw [areaCharge_sum]
  have h0 : 0 ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/2) := by positivity
  linarith only [n, blocks, base, h0, mul_le_mul_of_nonneg_left room (Nat.cast_nonneg m)]

theorem areaCharge_total (area : Fin m → Finset V) (t : Track G P σ) (hg : 0 < g)
    (mlo : (k : ℝ)^(1 - η ξ) ≤ m)
    (n : (∑ i, ((area i).card : ℝ)) ≤ 5 * (k : ℝ)^(3 - ξ))
    (lower : (k : ℝ) ≤ (g : ℝ) * (k : ℝ)^(η ξ))
    (upper : (g : ℝ) ≤ (k : ℝ)^(2 - ξ + η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(2 - ξ + 1000 * η ξ) / g⌉₊)
    (hC : (C : ℝ) ≤ (k : ℝ)^(η ξ))
    (blocks : ∀ i, (Reserve.blocks t g (area i)).card ≤ Z + C) :
    (∑ i, areaCharge t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/3) := by
  refine s.charge_of_total area t mlo n ?_
  rw [mul_sum]
  have cost (i : Fin m) :
      ((g : ℝ) + k) * (Reserve.blocks t g (area i)).card ≤ (k : ℝ)^(2 - ξ/2) := by
    have le : ((Reserve.blocks t g (area i)).card : ℝ) ≤ (Z : ℝ) + C := by
      exact_mod_cast blocks i
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans
      (s.block_price hg lower upper hZ hC)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
    sum_le_sum (s := univ) (fun i _ => cost i)

end LargeTransversals.Upper.Cube.Sampling.Scale

end

end

section

noncomputable section

/-!
# Propagating the reservation budget

The old wall costs at most the old row allowance. The gain in the
number of gates pays for it and the new charge, even if the subsequent
ordering and return steps retain only the square root of that gain.
-/

namespace LargeTransversals.Upper.Cube.Sampling.Scale

open Finset SimpleGraph Real Search

variable {V ι Y : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k m g H : ℕ} {ξ : ℝ} {t : Track G P σ} {old : Finset V}
    {raw : Finset Y} {parents : Y → Finset (Fin m)} {group : Fin m → ι}
    {area : Fin m → Finset V}

variable (s : Scale ξ k)
include s

theorem sample_price (hm : 0 < m) (upper : raw.card ≤ H) {w : Fin m → ℝ}
    (total : (∑ i, w i) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/3))
    (U : Reserved ξ k raw parents group w) :
    (∑ i ∈ U.sample, w i) ≤ (H : ℝ) * (k : ℝ)^(1 - ξ/3 + η ξ) := by
  have hp := zero_lt_one.trans s.big
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply le_of_mul_le_mul_right _ hM
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (∑ i, w i) * raw.card * (k : ℝ)^(η ξ) := U.cost
    _ ≤ ((m : ℝ) * (k : ℝ)^(2 - ξ/3)) * H * (k : ℝ)^(η ξ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul total (Nat.cast_le.mpr upper) (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    _ = (H : ℝ) * (k : ℝ)^(2 - ξ/3 + η ξ) * m := by rw [rpow_add hp]; ring
    _ = _ := by
      rw [show 2 - ξ/3 + η ξ = 1 - ξ/3 + η ξ + 1 by ring, rpow_add hp, rpow_one]
      ring

private theorem merge (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ H) {u x : ℝ}
    (hx : 1 - ξ/8 ≤ x)
    (bound : u ≤ (m : ℝ) * (k : ℝ)^x + H * (k : ℝ)^(1 - ξ/3 + η ξ)) :
    u * (k : ℝ)^(gain ξ/2) ≤ H * (k : ℝ)^x := by
  have hp := zero_lt_one.trans s.big
  have old : 16 * (m : ℝ) * (k : ℝ)^(gain ξ/2) ≤ H := by
    rw [mul_comm 16, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (s.absorb (by unfold gain η; linarith [s.pos]))
      (Nat.cast_nonneg _)).trans growth
  have extra : 16 * (k : ℝ)^(1 - ξ/3 + η ξ) * (k : ℝ)^(gain ξ/2) ≤ (k : ℝ)^x := by
    rw [mul_assoc, ← rpow_add hp]
    exact s.absorb (by unfold gain η; linarith [s.pos])
  have h0 : 0 ≤ (H : ℝ) * (k : ℝ)^x := by positivity
  have added := mul_le_mul_of_nonneg_right bound (rpow_pos_of_pos hp (gain ξ/2)).le
  have left := mul_le_mul_of_nonneg_right old (rpow_pos_of_pos hp x).le
  have right := mul_le_mul_of_nonneg_left extra (Nat.cast_nonneg H)
  linarith only [h0, added, left, right]

/-- The reserved blocks cover every sampled area. Their number is small
relative to the unthinned bucket size H. -/
theorem pay (ho : WallBudget ξ k m t g old) (hg : 0 < g) (hm : 0 < m)
    (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ H)
    (upper : raw.card ≤ H)
    (total : (∑ i, areaCharge t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/3))
    (U : Reserved ξ k raw parents group (areaCharge t g k area)) :
    ((Reserve.blocks t g (nextWall t g old area U.sample)).card : ℝ) *
        (k : ℝ)^(η ξ) ≤ H ∧
      ∀ m' : ℕ, (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(gain ξ/2) →
        WallBudget ξ k m' t g (nextWall t g old area U.sample) := by
  have hp := zero_lt_one.trans s.big
  let new := nextWall t g old area U.sample
  have pay := s.sample_price hm upper total U
  obtain ⟨vertices, blocks⟩ := nextWall_bill t old hg k area U.sample
  have sized : (new.card : ℝ) * (k : ℝ)^(gain ξ/2) ≤ H * (k : ℝ)^(1 - ξ/8) :=
    s.merge growth le_rfl (vertices.trans (add_le_add ho.size pay))
  have counted : ((Reserve.blocks t g new).card : ℝ) * (k : ℝ)^(gain ξ/2) ≤ H := by
    have dirty := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr ho.dirty) hp.le
    have bill := blocks.trans (add_le_add dirty pay)
    have bill' : ((Reserve.blocks t g new).card : ℝ) * k ≤
        (m : ℝ) * (k : ℝ)^(1 : ℝ) + H * (k : ℝ)^(1 - ξ/3 + η ξ) := by
      rw [rpow_one]
      exact bill
    have h := s.merge growth (show 1 - ξ/8 ≤ 1 by linarith [s.pos]) bill'
    rw [rpow_one] at h
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    exact h
  constructor
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.big.le
      (show η ξ ≤ gain ξ/2 by unfold gain η; linarith [s.pos]))
      (Nat.cast_nonneg _)).trans counted
  intro m' large
  have hq := rpow_pos_of_pos hp (gain ξ/2)
  refine ⟨Nat.cast_le.mp (le_of_mul_le_mul_right (counted.trans large) hq), ?_⟩
  apply le_of_mul_le_mul_right _ hq
  refine sized.trans ?_
  rw [mul_right_comm (m' : ℝ)]
  exact mul_le_mul_of_nonneg_right large (by positivity)

end LargeTransversals.Upper.Cube.Sampling.Scale

end

end

section

noncomputable section

/-!
# Paying for the number of groups after ordering

Each new group has a sampled pivot. At most the number of reserved rows
are therefore needed as group names. This estimate allows a further
loss of a power with exponent 99η between the bucket and the next rows.
-/

namespace LargeTransversals.Upper.Cube.Sampling.Scale

open Finset Real Search

variable {Y ι : Type*} {m m' H n k : ℕ} {ξ : ℝ}
    {raw : Finset Y} {parents : Y → Finset (Fin m)} {group : Fin m → ι}
    {w : Fin m → ℝ}
    (s : Scale ξ k)
include s

theorem first_group (lo : (k : ℝ)^(1 - η ξ) ≤ m) (one : n ≤ 1) :
    (n : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ m := by
  have hn : (n : ℝ) ≤ 1 := by exact_mod_cast one
  exact (mul_le_of_le_one_left (by positivity) hn).trans
    ((rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos])).trans lo)

theorem next_groups (U : Reserved ξ k raw parents group w)
    (upper : raw.card ≤ H) (retained : (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ))
    (pivots : n ≤ U.sample.card) :
    (n : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ m' := by
  have hp := zero_lt_one.trans s.big
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (100*η ξ))
  rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
  calc
    _ ≤ (U.sample.card : ℝ) * k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pivots) hp.le
    _ ≤ (raw.card : ℝ) * (k : ℝ)^(η ξ) := U.size
    _ ≤ ((m' : ℝ) * (k : ℝ)^(99*η ξ)) * (k : ℝ)^(η ξ) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr upper).trans retained) (by positivity)
    _ = _ := by rw [mul_assoc, ← rpow_add hp, show 99*η ξ + η ξ = 100*η ξ by ring]

theorem retained_for_wall (retained : (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ)) :
    (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(gain ξ/2) :=
  retained.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.big.le
    (by unfold gain η; linarith [s.pos])) (Nat.cast_nonneg _))

theorem next_growth (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ H)
    (retained : (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(gain ξ/2)) :
    (m : ℝ) * (k : ℝ)^(gain ξ/2) ≤ m' := by
  have hp := zero_lt_one.trans s.big
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (gain ξ/2))
  rw [mul_assoc, ← rpow_add hp, add_halves]
  exact growth.trans retained

end LargeTransversals.Upper.Cube.Sampling.Scale

end

end

section

noncomputable section

/-!
# Checking the actual mesh of the stable cycle

The arm parameters and the upper bound on the length of the missed cycle
suffice for both mesh inequalities. No extra asymptotic threshold is needed.
-/

namespace LargeTransversals.Upper.Cube.Sampling

open Finset Real SimpleGraph Search Search.Schedule

variable {ξ : ℝ} {k m n g M d Z w : ℕ}

/-- Basic mesh estimates used in the cost bound. -/
structure Mesh (ξ : ℝ) (k g c : ℕ) : Prop where
  pos : 0 < g
  lower : (k : ℝ) ≤ (g : ℝ) * (k : ℝ)^(η ξ)
  upper : (g : ℝ) ≤ (k : ℝ)^(2 - ξ + η ξ)
  overhead : ((400*c+4 : ℕ) : ℝ) ≤ (k : ℝ)^(η ξ)

private theorem mesh_floor (large : Schedule.Large ξ k M)
    (marks : k/5000 ≤ d) (eq : g = d/(100*scale M)) :
    0 < g ∧ k ≤ g * (10^7 * scale M) := by
  have h := large.huge
  have sc := large_scale M
  have hg : 0 < g := by
    rw [eq]
    exact Nat.div_pos (by omega) (by omega)
  have hlt : d < 100*scale M*(g+1) := by
    have hmod := Nat.mod_lt d (show 0 < 100 * scale M by omega)
    have hsum := Nat.mod_add_div d (100 * scale M)
    rw [← eq] at hsum
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨hg, ?_⟩
  calc
    k ≤ 5000 * (d+1) := by omega
    _ ≤ 5000 * (100*scale M*(g+1)) := Nat.mul_le_mul_left _ hlt
    _ ≤ 5000 * (100*scale M*(g+g)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = g * (10^6 * scale M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

namespace Scale

variable (s : Scale ξ k)
include s

theorem log_le : (logK k : ℝ) ≤ (k : ℝ)^(η ξ) := by
  have hk : 0 < k := Nat.cast_pos.mp (zero_lt_one.trans s.big)
  have hk3 : k ≤ k^3 := by simpa using (Nat.pow_le_pow_right hk (by decide : 1 ≤ 3))
  exact (s.logs k hk3).trans (rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos]))

theorem mesh_of_numbers (large : Schedule.Large ξ k M)
    (marks : k/5000 ≤ d) (eq : g = d/(100*scale M))
    (order : (n : ℝ) ≤ (k : ℝ)^(3 - ξ)) (paid : k*d ≤ 10^7*n) :
    Mesh ξ k g (scale M) := by
  have hp := zero_lt_one.trans s.big
  have cap := large.log
  have sc := large_scale M
  obtain ⟨hg, small⟩ := mesh_floor large marks eq
  refine ⟨hg, ?_, ?_, ?_⟩
  · have hl : k ≤ g * logK k := small.trans (Nat.mul_le_mul_left _ cap)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.log_le (Nat.cast_nonneg _))
    exact_mod_cast hl
  · have high : (10:ℝ)^7 ≤ (k : ℝ)^(η ξ) := by
      refine le_trans ?_ s.log_le
      exact_mod_cast (show 10^7 ≤ logK k by omega)
    have bound : (k : ℝ) * g ≤ (10 : ℝ)^7 * n := by
      have le : g ≤ d := eq.trans_le (Nat.div_le_self _ _)
      exact_mod_cast (Nat.mul_le_mul_left k le).trans paid
    apply le_of_mul_le_mul_left _ hp
    refine (bound.trans (mul_le_mul high order (Nat.cast_nonneg _) (by positivity))).trans_eq ?_
    calc
      _ = (k : ℝ)^(η ξ + (3 - ξ)) := (rpow_add hp _ _).symm
      _ = (k : ℝ)^(1 + (2 - ξ + η ξ)) := by congr 1; ring
      _ = _ := by rw [rpow_add hp 1, rpow_one]
  · exact (Nat.cast_le.mpr (show 400*scale M + 4 ≤ logK k by omega)).trans s.log_le

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}

/-- A direct specialization to the cycle and the width carried by Arms. -/
theorem mesh (z : Arms G F X 0 b) (large : Schedule.Large ξ k M)
    (std : Standard k (scale M) b) (gl : Cube.Global G F D X ξ k)
    (paid : k*z.d.length ≤ 10^7*Fintype.card V)
    (eq : g = z.d.length/(100*b.scale)) : Mesh ξ k g b.scale := by
  have marks := z.toAnchored.length
  rw [std.r] at marks
  rw [std.depth] at eq ⊢
  exact s.mesh_of_numbers large marks eq gl.order paid

/-- The extra blocks met by a starting interval of length at most d are
covered by the same uniform constant for every retained row. -/
theorem charge_mesh (z : Arms G F X 0 b) (large : Schedule.Large ξ k M)
    (std : Standard k (scale M) b) (gl : Cube.Global G F D X ξ k)
    (paid : k*z.d.length ≤ 10^7*Fintype.card V)
    (eq : g = z.d.length/(100*b.scale))
    (area : Fin m → Finset V) (mlo : (k : ℝ)^(1 - η ξ) ≤ m)
    (mass : (∑ i, ((area i).card : ℝ)) ≤ 5 * (k : ℝ)^(3 - ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(2 - ξ + 1000 * η ξ) / g⌉₊)
    (hw : w ≤ z.d.length)
    (blocks : ∀ i, (Reserve.blocks z.t g (area i)).card ≤ Z + 1 + (2*(w/g)+3)) :
    (∑ i, areaCharge z.t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2 - ξ/3) := by
  have bounds := s.mesh z large std gl paid eq
  have extra := Parents.overhead eq hw
  refine s.areaCharge_total area z.t bounds.pos mlo mass bounds.lower bounds.upper hZ
    bounds.overhead (fun i => (blocks i).trans ?_)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left extra _

end Scale
end LargeTransversals.Upper.Cube.Sampling

end

end
