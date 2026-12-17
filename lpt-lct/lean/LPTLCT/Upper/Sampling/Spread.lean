module

public import LPTLCT.Upper.Sectors.Sample
public import LPTLCT.Upper.Parallel.Panels

@[expose] public section

section

noncomputable section

/-!
# A common sample for all gates

Each gate has an exact length supply list from a single earlier group.
The weight is charged only once for a row used at several gates.
-/

namespace LargeTransversals.Upper.Poly.Spread

open Finset Search

variable {m : ℕ}

structure Cover (k : ℕ) (Y : Finset ℕ) (Q : ℕ → Finset (Fin m))
    (g : Fin m → ℕ) (w : Fin m → ℝ) where
  sample : Finset (Fin m)
  options : ℕ → Finset (Fin m)
  source : ∀ y ∈ Y, options y ⊆ Q y
  chosen : ∀ y ∈ Y, options y ⊆ sample
  same : ∀ y ∈ Y, ∀ i ∈ options y, ∀ j ∈ options y, g i = g j
  card : ∀ y ∈ Y, (options y).card = logK k^740
  cost : (∑ i ∈ sample, w i) * m * k ≤ (∑ i, w i) * Y.card *
    (k : ℝ)^(0.65 * η (slack k))

def AllGates (k : ℕ) : Prop :=
  ∀ {m Δ : ℕ} {Y : Finset ℕ} {P : ℕ → Finset (Fin m)} {g : Fin m → ℕ},
    Cube.Sampling.Data (slack k) k Δ Y P g →
      ∀ Q : ℕ → Finset (Fin m),
        (∀ y ∈ Y, Δ / (2 * logK k^8) ≤ (Q y).card) →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → Nonempty (Cover k Y Q g w)

end LargeTransversals.Upper.Poly.Spread

end

end

section

noncomputable section

/-!
# Partition the gates by a supplying multiplicity

At every gate retain a most populated dyadic bin of parent groups.
All values of the bin index are used. This lets the samples from
the different bins cover the entire gate set.
-/

namespace LargeTransversals.Upper.Poly.Spread
open Finset Search Cube.Sampling

variable {m δ : ℕ} {Y : Finset ℕ} {Q : ℕ → Finset (Fin m)} {g : Fin m → ℕ}

private theorem heaviest (S : Finset (Fin m)) (f : Fin m → ℕ)
    (hf : ∀ i ∈ S, f i < logK m) :
    ∃ r : ℕ, r < logK m ∧ S.card ≤ logK m * (S.filter fun i => f i = r).card := by
  let t := range (logK m)
  let w (r : ℕ) := (S.filter fun i => f i = r).card
  have hn : t.Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  obtain ⟨r, hr, top⟩ := exists_max_image t w hn
  refine ⟨r, mem_range.mp hr, ?_⟩
  have maps : Set.MapsTo f ↑S ↑t := fun i hi => mem_range.mpr (hf i hi)
  calc
    _ = ∑ j ∈ t, w j := card_eq_sum_card_fiberwise maps
    _ ≤ t.card • w r := sum_le_card_nsmul _ _ _ top
    _ = _ := by rw [smul_eq_mul, card_range]

theorem bins (g : Fin m → ℕ) (many : ∀ y ∈ Y, δ ≤ (Q y).card) :
    ∃ r : ℕ → ℕ, (Y.image r).card ≤ logK m ∧
      ∀ a ∈ Y.image r, ∃ B : Binned δ (Y.filter fun y => r y = a) Q g,
        B.keep = Y.filter (fun y => r y = a) := by
  let count (y a : ℕ) := ((Q y).filter fun j => g j = a).card
  let d (y : ℕ) (i : Fin m) := Nat.log 2 (count y (g i))
  have less (y : ℕ) (i : Fin m) (_ : i ∈ Q y) : d y i < logK m := by
    apply Nat.lt_succ_of_le
    apply Nat.log_mono_right
    exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  choose r hr heavy using fun y => heaviest (Q y) (d y) (less y)
  have sub : Y.image r ⊆ range (logK m) := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hr y)
  refine ⟨r, (card_le_card sub).trans_eq (card_range _), ?_⟩
  intro a _
  let A (y : ℕ) := (Q y).filter fun i => d y i = r y
  let T := Y.filter fun y => r y = a
  have piece (y : ℕ) (hy : y ∈ T) (b : ℕ) (hb : b ∈ (A y).image g) :
      2^a ≤ count y b ∧ count y b < 2 * 2^a := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    have hv : i ∈ (Q y).filter (fun j => g j = g i) :=
      mem_filter.mpr ⟨(mem_filter.mp hi).1, rfl⟩
    have hp : count y (g i) ≠ 0 := card_ne_zero.mpr ⟨i, hv⟩
    have he : Nat.log 2 (count y (g i)) = a :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hy).2
    rw [← he, mul_comm 2, ← Nat.pow_succ]
    exact ⟨Nat.pow_log_le_self _ hp, Nat.lt_pow_succ_log_self (by decide) _⟩
  refine ⟨⟨T, Subset.rfl, Nat.le_mul_of_pos_left _ (Nat.succ_pos _), 2^a, by positivity,
    fun y => (A y).image g, fun _ => image_mono g (subset_univ _),
    ?_, fun y hy b hb => (piece y hy b hb).1⟩, rfl⟩
  intro y hy
  have bound (b) (hb : b ∈ (A y).image g) :
      ((A y).filter fun j => g j = b).card ≤ 2 * 2^a := by
    have hA : A y ⊆ Q y := filter_subset _ _
    exact (card_le_card (filter_subset_filter _ hA)).trans (piece y hy b hb).2.le
  refine ((many y (mem_filter.mp hy).1).trans (heavy y)).trans (Nat.mul_le_mul_left _ ?_)
  calc
    (A y).card = ∑ b ∈ (A y).image g, ((A y).filter fun j => g j = b).card :=
      card_eq_sum_card_image _ _
    _ ≤ ((A y).image g).card • (2*2^a) := sum_le_card_nsmul _ _ _ bound
    _ = _ := smul_eq_mul _ _

/-- Overlap of samples from different bins can only reduce the cost. -/
theorem union_cost (F : Finset ℕ) (U : ℕ → Finset (Fin m))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ F.biUnion U, w i) ≤ ∑ a ∈ F, ∑ i ∈ U a, w i := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hn : 0 ≤ ∑ i ∈ U a ∩ F.biUnion U, w i := sum_nonneg fun i _ => hw i
    have heq : (∑ i ∈ U a ∪ F.biUnion U, w i) + (∑ i ∈ U a ∩ F.biUnion U, w i) =
        (∑ i ∈ U a, w i) + ∑ i ∈ F.biUnion U, w i := sum_union_inter
    linarith only [ih, hn, heq]

end LargeTransversals.Upper.Poly.Spread

end

end

section

noncomputable section

/-!
# The cost of using all multiplicity bins

We work pointwise with the slack of the current iteration. The reduction
of each eligible set and the number of bins both fit within the slack.
-/

namespace LargeTransversals.Upper.Poly.Spread
open Finset Search Real Cube.Sampling

variable {k m Δ : ℕ} {Y : Finset ℕ} {P : ℕ → Finset (Fin m)} {g : Fin m → ℕ}

/-- Lower degree of the restricted parent list. -/
def reduced (k Δ : ℕ) := Δ / (2 * logK k ^ 8)

theorem log_cost (r : Regular k) {d : ℕ} (hd : d ≤ 740) :
    (logK k : ℝ)^d ≤ (k : ℝ)^(η (slack k) / 128) := by
  have one : (1 : ℝ) ≤ logK k := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK k)
  have hc : (d : ℝ) ≤ 740 := by exact_mod_cast hd
  have hD : (10 : ℝ)^6 ≤ D := by exact_mod_cast D_ge
  rw [show η (slack k) / 128 = (1/128) * η (slack k) by ring, r.rpow, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le one (by linarith only [hc, hD])

variable (r : Regular k) (s : Cube.Sampling.Scale (slack k) k)
include r s

theorem exact_room :
    ((logK k ^ 740 : ℕ) : ℝ) ≤ expectation (slack k) k / 2 := by
  have hp := zero_lt_one.trans s.big
  rw [Nat.cast_pow]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul (log_cost r le_rfl) (by linarith only [s.slack])
    (by norm_num) (by positivity)).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le s.big.le (by linarith [s.eta_pos])

variable (d : Cube.Sampling.Data (slack k) k Δ Y P g)
include d

private theorem groups_lower :
    4 * (logK k : ℝ)^8 * (2 * logK m * expectation (slack k) k) *
      ((univ.image g).card : ℝ) ≤ Δ := by
  have hp := zero_lt_one.trans s.big
  have cap : 4 * (logK k : ℝ)^8 * (2 * logK m * expectation (slack k) k) * Y.card ≤
      (k : ℝ)^(1 - 100*η (slack k)) * (k : ℝ)^(1 - η (slack k)/3) := by
    let a := (k : ℝ)^(η (slack k)/128)
    have h4 : (4 : ℝ) ≤ a := by unfold a; linarith only [s.slack]
    have h2 : (2 : ℝ) ≤ a := by linarith
    have ha : 0 < a := by linarith
    have he : 0 < expectation (slack k) k := by unfold expectation; positivity
    calc
      _ ≤ a * a * (a * a * expectation (slack k) k) *
          (k : ℝ)^(2 - slack k + η (slack k)) :=
        mul_le_mul (mul_le_mul (mul_le_mul h4 (log_cost r (by decide)) (by positivity) ha.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul h2 (s.logs m d.rows)
            (by positivity) ha.le) he.le) (by positivity) (by positivity))
          d.upper (by positivity) (by positivity)
      _ ≤ _ := by
        unfold a expectation
        simp only [← rpow_add hp]
        apply rpow_le_rpow_of_exponent_le s.big.le
        unfold η
        linarith only [s.pos]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (s.positive d).2)
  rw [mul_right_comm, mul_comm _ ((univ.image g).card : ℝ)]
  refine (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right d.groups (by positivity)).trans d.mass

private theorem enough_for_rounding : 2 * logK k ^ 8 ≤ Δ := by
  have ht : (1 : ℝ) ≤ logK m := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK m)
  have hs : (1 : ℝ) ≤ (univ.image g).card := by
    let i : Fin m := ⟨0,d.pos⟩
    exact_mod_cast (show 1 ≤ (univ.image g).card from
      card_pos.mpr ⟨g i, mem_image_of_mem _ (mem_univ _)⟩)
  have he : 1 ≤ 2 * (logK m : ℝ) * expectation (slack k) k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ht)
      (le_trans (by norm_num) s.two)
  have hd := groups_lower r s d
  have base : 2 * (logK k : ℝ)^8 ≤ (Δ : ℝ) := by
    refine le_trans ?_ hd
    refine le_trans ?_ (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (zero_le_one.trans he)) hs)
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity) he)
  exact_mod_cast base

theorem reduced_pos : 0 < reduced k Δ :=
  Nat.div_pos (enough_for_rounding r s d) (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))

theorem rounded :
    (Δ : ℝ) ≤ (4 * (logK k : ℝ)^8) * (reduced k Δ : ℝ) := by
  have h := ArmNumbers.rounded (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))
    (enough_for_rounding r s d)
  rw [← Nat.mul_assoc, show (2:ℕ)*2 = 4 by decide] at h
  unfold reduced
  exact_mod_cast h

theorem degree_price :
    2 * (logK m : ℝ) * expectation (slack k) k * (univ.image g).card ≤ reduced k Δ := by
  have hL : 0 < logK k := Nat.succ_pos _
  apply le_of_mul_le_mul_left (a := 4 * (logK k : ℝ)^8) _ (by positivity)
  rw [← mul_assoc]
  exact (groups_lower r s d).trans (rounded r s d)

theorem bin_price {Z : Finset ℕ} {Q : ℕ → Finset (Fin m)}
    (B : Binned (reduced k Δ) Z Q g) (nonempty : B.keep.Nonempty) :
    expectation (slack k) k ≤ B.q := by
  obtain ⟨y, hy⟩ := nonempty
  have groups : 0 < ((univ.image g).card : ℝ) := by
    let i : Fin m := ⟨0, d.pos⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨g i, mem_image_of_mem _ (mem_univ _)⟩)
  have hL : 0 < logK m := Nat.succ_pos _
  have hB : (reduced k Δ : ℝ) ≤
      (logK m : ℝ) * ((univ.image g).card * (2*(B.q : ℝ))) := by
    have b := (B.mass y hy).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (card_le_card (B.within y))))
    exact_mod_cast b
  apply le_of_mul_le_mul_left (a := 2 * (logK m : ℝ) * (univ.image g).card) _ (by positivity)
  linarith only [degree_price r s d, hB]

end LargeTransversals.Upper.Poly.Spread

end

end

section

noncomputable section

/-!
# Combining the costs at all dyadic scales
-/

namespace LargeTransversals.Upper.Poly.Spread
open Finset Search Real Cube.Sampling

variable {k m Δ : ℕ} {Y : Finset ℕ} {P : ℕ → Finset (Fin m)} {g : Fin m → ℕ}
    (r : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (d : Cube.Sampling.Data (slack k) k Δ Y P g)

include r s d

theorem overhead :
    8 * (expectation (slack k) k)^2 * (logK m : ℝ) * logK m * (4 * (logK k : ℝ)^8) ≤
      (k : ℝ)^(η (slack k)/4) := by
  have hp := zero_lt_one.trans s.big
  let a := (k : ℝ)^(η (slack k)/128)
  have h8 : (8:ℝ) ≤ a := by unfold a; linarith only [s.slack]
  have h4 : (4:ℝ) ≤ a := by linarith
  have ha : 0 < a := by linarith
  have hL := s.logs m d.rows
  rw [sq]
  unfold expectation
  calc
    _ ≤ a * ((k : ℝ)^(η (slack k)/32) * (k : ℝ)^(η (slack k)/32)) * a * a * (a*a) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h8 (by positivity))
        hL (by positivity) (by positivity)) hL (by positivity) (by positivity))
        (mul_le_mul h4 (log_cost r (by decide)) (by positivity) ha.le)
        (by positivity) (by positivity)
    _ ≤ _ := by
      unfold a
      simp only [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.big.le (by linarith only [s.eta_pos])

theorem budget {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (pay : c * reduced k Δ ≤
      (logK m : ℝ) * (8 * (expectation (slack k) k)^2 * logK m * t)) :
    c * m * k ≤ t * Y.card * (k : ℝ)^(0.65 * η (slack k)) := by
  have hp := zero_lt_one.trans s.big
  have price : c * Δ ≤ t * (k : ℝ)^(η (slack k)/4) := by
    calc
      _ ≤ c * (4 * (logK k : ℝ)^8 * reduced k Δ) :=
        mul_le_mul_of_nonneg_left (rounded r s d) hc
      _ = c * reduced k Δ * (4 * (logK k : ℝ)^8) := by ring
      _ ≤ ((logK m : ℝ) * (8 * (expectation (slack k) k)^2 * logK m * t)) *
          (4 * (logK k : ℝ)^8) := mul_le_mul_of_nonneg_right pay (by positivity)
      _ = t * (8 * (expectation (slack k) k)^2 * logK m * logK m *
          (4 * (logK k : ℝ)^8)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (overhead r s d) ht
  have exponent : (k:ℝ)^(η (slack k)/4) * k ≤
      (k:ℝ)^(0.65*η (slack k)) * (k:ℝ)^(1-η (slack k)/3) := by
    rw [← rpow_add hp, show (k : ℝ)^(η (slack k)/4) * k =
      (k : ℝ)^(η (slack k)/4 + 1) by rw [rpow_add hp, rpow_one]]
    exact rpow_le_rpow_of_exponent_le s.big.le (by linarith only [s.eta_pos])
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (1-η (slack k)/3))
  calc
    _ = c * ((m:ℝ) * (k:ℝ)^(1-η (slack k)/3)) * k := by ring
    _ ≤ c * ((Δ:ℝ) * Y.card) * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.mass hc) hp.le
    _ = c * Δ * Y.card * k := by ring
    _ ≤ (t * (k:ℝ)^(η (slack k)/4)) * Y.card * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)) hp.le
    _ = t * Y.card * ((k:ℝ)^(η (slack k)/4)*k) := by ring
    _ ≤ t * Y.card * ((k:ℝ)^(0.65*η (slack k)) * (k:ℝ)^(1-η (slack k)/3)) :=
      mul_le_mul_of_nonneg_left exponent (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end LargeTransversals.Upper.Poly.Spread

end

end

section

noncomputable section

/-!
# A weighted sample simultaneously covering all gates

The choice at the first stage is made independently for each occupied
multiplicity bin. The union of the resulting row sets supplies every
gate with a list of the required size.
-/

namespace LargeTransversals.Upper.Poly.Spread

open Finset Search Real Cube.Sampling

variable {k m Δ : ℕ} {Y : Finset ℕ} {P : ℕ → Finset (Fin m)} {g : Fin m → ℕ}

theorem cover (r : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (data : Cube.Sampling.Data (slack k) k Δ Y P g)
    (Q : ℕ → Finset (Fin m)) (many : ∀ y ∈ Y, Δ / (2 * logK k^8) ≤ (Q y).card)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Nonempty (Cover k Y Q g w) := by
  obtain ⟨binOf, short, parts⟩ := bins (δ := reduced k Δ) g many
  let F := Y.image binOf
  let h := expectation (slack k) k
  have each (a) (ha : a ∈ F) :
      ∃ (U : Finset (Fin m)) (c : ℕ → ℕ),
        (∑ i ∈ U, w i) * reduced k Δ ≤ 8 * h^2 * logK m * ∑ i, w i ∧
          ∀ y ∈ Y, binOf y = a →
            h/2 ≤ ((U ∩ ((Q y).filter fun i => g i = c y)).card : ℝ) := by
    obtain ⟨B, all⟩ := parts a ha
    have nonempty : B.keep.Nonempty := by
      obtain ⟨y, hy, he⟩ := mem_image.mp ha
      rw [all]
      exact ⟨y, mem_filter.mpr ⟨hy, he⟩⟩
    have few : 4 * ((Y.filter fun y => binOf y = a).card : ℝ) < exp (h/12) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by norm_num)) (s.few data)
    obtain ⟨U, c, cheap, hits⟩ := B.selectRows data.pos (reduced_pos r s data)
      s.two (bin_price r s data B nonempty) few w hw
    rw [all] at hits
    exact ⟨U, c, cheap, fun y hy he => hits y (mem_filter.mpr ⟨hy, he⟩)⟩
  choose! U c cheap hits using each
  have lists (y) (hy : y ∈ Y) :
      ∃ V ⊆ U (binOf y) ∩ ((Q y).filter fun i => g i = c (binOf y) y), V.card = logK k^740 :=
    exists_subset_card_eq (Nat.cast_le.mp ((exact_room r s).trans
      (hits _ (mem_image_of_mem _ hy) y hy rfl)))
  choose! V sub count using lists
  refine ⟨⟨F.biUnion U, V, ?_, ?_, ?_, count, ?_⟩⟩
  · exact fun y hy i hi => (mem_filter.mp (mem_inter.mp (sub y hy hi)).2).1
  · exact fun y hy i hi => mem_biUnion.mpr
      ⟨binOf y, mem_image_of_mem _ hy, (mem_inter.mp (sub y hy hi)).1⟩
  · exact fun y hy i hi j hj => (mem_filter.mp (mem_inter.mp (sub y hy hi)).2).2.trans
      (mem_filter.mp (mem_inter.mp (sub y hy hj)).2).2.symm
  · have hn : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
    refine budget r s data (sum_nonneg fun i _ => hw i) hn ?_
    calc
      _ ≤ (∑ a ∈ F, ∑ i ∈ U a, w i) * (reduced k Δ : ℝ) :=
        mul_le_mul_of_nonneg_right (union_cost F U w hw) (Nat.cast_nonneg _)
      _ = ∑ a ∈ F, (∑ i ∈ U a, w i) * (reduced k Δ : ℝ) := sum_mul _ _ _
      _ ≤ ∑ _ ∈ F, 8 * h^2 * logK m * ∑ i, w i := sum_le_sum cheap
      _ = (F.card : ℝ) * (8 * h^2 * logK m * ∑ i, w i) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short) (by positivity)

theorem allGates (r : Regular k) (s : Cube.Sampling.Scale (slack k) k) : AllGates k := by
  intro m Δ Y P g data
  exact cover r s data

end LargeTransversals.Upper.Poly.Spread

end

end

section

noncomputable section

/-!
# The union over two panel indices

A single normalized weight controls both the number of rows and their
physical charge. One copy of this weight suffices even when the possible
rows of a gate depend on the two indices.
-/

namespace LargeTransversals.Upper.Poly.Spread
open Finset Search Cube.Sampling Real

variable {k m Δ : ℕ} {Y : Finset ℕ} {P : ℕ → Finset (Fin m)} {g : Fin m → ℕ}

theorem degree (r : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (data : Cube.Sampling.Data (slack k) k Δ Y P g) :
    0 < Δ ∧ 1 / (Δ : ℝ) ≤ Atlas.tol k := by
  have hL : 0 < logK k := Nat.succ_pos _
  have hd : 0 < 2 * logK k ^ 8 := by positivity
  have bound := (Nat.le_div_iff_mul_le hd).mp
    (show 1 ≤ Δ / (2 * logK k ^ 8) from reduced_pos r s data)
  have low : logK k ^ 8 ≤ Δ := by omega
  refine ⟨(s.positive data).1, ?_⟩
  rw [Atlas.tol, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast low)

private theorem union_bound {ι : Type*} (F : Finset ι) (S : ι → Finset (Fin m))
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ F.biUnion S, f i) ≤ ∑ u ∈ F, ∑ i ∈ S u, f i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert u F hu ih =>
    rw [biUnion_insert, sum_insert hu]
    have hn : 0 ≤ ∑ i ∈ S u ∩ F.biUnion S, f i := sum_nonneg fun i _ => hf i
    have heq : (∑ i ∈ S u ∪ F.biUnion S, f i) + (∑ i ∈ S u ∩ F.biUnion S, f i) =
        (∑ i ∈ S u, f i) + ∑ i ∈ F.biUnion S, f i := sum_union_inter
    linarith only [ih, hn, heq]

theorem panel_price (r : Regular k) (high : 10 ≤ logK k) :
    2 * (Fintype.card (Index k × Index k) : ℝ) * (k : ℝ)^(0.65 * η (slack k)) ≤
      (k : ℝ)^(0.8 * η (slack k)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast ((by decide : 0 < 2).trans_le r.big)
  have eta : 0 < η (slack k) := by unfold η; exact div_pos r.pos (by norm_num)
  have count : 2 * (Fintype.card (Index k × Index k) : ℝ) ≤ (logK k : ℝ)^81 := by
    rw [Fintype.card_prod, Fintype.card_fin, panels_eq, Nat.cast_mul, Nat.cast_pow,
      ← pow_add]
    have hlo : (2:ℝ) ≤ logK k := by exact_mod_cast ((by decide : 2 ≤ 10).trans high)
    exact (mul_le_mul_of_nonneg_right hlo (by positivity)).trans_eq
      (pow_succ' (logK k : ℝ) 80).symm
  refine (mul_le_mul_of_nonneg_right (count.trans (log_cost r (by decide)))
    (by positivity)).trans ?_
  rw [← rpow_add hp]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast ((by decide : 1 ≤ 2).trans r.big)
  exact rpow_le_rpow_of_exponent_le hk (by linarith only [eta])

private theorem combined (r : Regular k) (high : 10 ≤ logK k) (hm : 0 < m)
    (Y : Finset ℕ) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (total : (∑ i, f i) ≤ 2 * m)
    (S : Index k × Index k → Finset (Fin m))
    (cost : ∀ u, (∑ i ∈ S u, f i) * m * k ≤ (∑ i, f i) * Y.card *
      (k : ℝ)^(0.65 * η (slack k))) :
    (∑ i ∈ univ.biUnion S, f i) * k ≤ (Y.card : ℝ) * (k : ℝ)^(0.8 * η (slack k)) := by
  let T : Finset (Index k × Index k) := univ
  have sum : (∑ u ∈ T, ∑ i ∈ S u, f i) * m * k ≤ (T.card : ℝ) *
      ((∑ i, f i) * Y.card * (k : ℝ)^(0.65 * η (slack k))) := by
    rw [sum_mul, sum_mul]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := T) (fun u _ => cost u)
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (∑ i ∈ T.biUnion S, f i) * m * k := by ring
    _ ≤ (∑ u ∈ T, ∑ i ∈ S u, f i) * m * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (union_bound T S f hf) hp.le)
        (Nat.cast_nonneg _)
    _ ≤ (T.card : ℝ) * ((∑ i, f i) * Y.card * (k : ℝ)^(0.65 * η (slack k))) := sum
    _ ≤ (T.card : ℝ) * ((2 * m) * Y.card * (k : ℝ)^(0.65 * η (slack k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg _)) (by positivity))
        (Nat.cast_nonneg _)
    _ = (m : ℝ) * ((Y.card : ℝ) * (2 * T.card * (k : ℝ)^(0.65 * η (slack k)))) := by ring
    _ ≤ _ := by
      unfold T
      rw [card_univ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (panel_price r high) (Nat.cast_nonneg _)) hp.le

theorem aggregate (r : Regular k) (high : 10 ≤ logK k) (hm : 0 < m)
    (Y : Finset ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧
      ∀ S : Index k × Index k → Finset (Fin m),
        (∀ u, (∑ i ∈ S u, f i) * m * k ≤ (∑ i, f i) * Y.card *
          (k : ℝ)^(0.65 * η (slack k))) →
        let U := univ.biUnion S
        (U.card : ℝ) * k ≤ Y.card * (k : ℝ)^(0.8 * η (slack k)) ∧
        (∑ i ∈ U, w i) * m * k ≤ (∑ i, w i) * Y.card * (k : ℝ)^(0.8 * η (slack k)) := by
  obtain ⟨f, hf, total, price⟩ := normalizeCost w hw
  refine ⟨f, hf, fun S cost => ?_⟩
  have pay := combined r high hm Y f hf total S cost
  obtain ⟨size, charge⟩ := price (univ.biUnion S)
  refine ⟨(mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _)).trans pay, ?_⟩
  refine (mul_le_mul_of_nonneg_right charge (Nat.cast_nonneg k)).trans ?_
  rw [mul_assoc, mul_assoc (∑ i, w i) (Y.card : ℝ)]
  exact mul_le_mul_of_nonneg_left pay (sum_nonneg fun i _ => hw i)

end LargeTransversals.Upper.Poly.Spread

end

end
