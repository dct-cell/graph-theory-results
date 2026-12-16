module

public import LPTLCT.Upper.ArmEstimates
public import LPTLCT.Upper.Search.ReserveAnchor

@[expose] public section

section

/-!
# Transport between row labels and parent coordinates

The sector subdivision works with actual positions on the track.
For geometric applications the same sample may be indexed by arbitrary
finite row labels. The two budgets are preserved under this change.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Filter

variable {ι : Type*} [Fintype ι] {k r L b : ℕ} {η β a bound : ℝ}
  {gates : Finset ℕ}

/-- Positions occupied by all the supplying bases. -/
def bases (x : ι → ℕ) := univ.image x

/-- Positions available to each gate. -/
def atGate (x : ι → ℕ) (anc : ℕ → Finset ι) (y : ℕ) := (anc y).image x

/-- The total weight at a position. This definition also works off the
image of the row map, where the sum is empty. -/
def mass (x : ι → ℕ) (w : ι → ℕ) (p : ℕ) := ∑ i with x i = p, w i

/-- Return from physical positions to supplying labels. -/
def pull (x : ι → ℕ) (U : Finset ℕ) := univ.filter fun i => x i ∈ U

variable {x : ι → ℕ} {anc : ℕ → Finset ι} {w : ι → ℕ} {U : Finset ℕ}

@[simp] theorem mem_pull {i : ι} : i ∈ pull x U ↔ x i ∈ U := by simp [pull]

theorem pull_bases (x : ι → ℕ) : pull x (bases x) = univ := by
  ext i
  exact iff_of_true (mem_pull.mpr (mem_image_of_mem x (mem_univ i))) (mem_univ _)

theorem pull_image (hu : U ⊆ bases x) : (pull x U).image x = U := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_pull.mp hi
  · intro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hu hp)
    exact mem_image_of_mem _ (mem_pull.mpr hp)

theorem pull_card (hx : Function.Injective x) (hu : U ⊆ bases x) :
    (pull x U).card = U.card :=
  (card_image_of_injective _ hx).symm.trans (congrArg Finset.card (pull_image hu))

theorem pull_sum (x : ι → ℕ) (w : ι → ℕ) (U : Finset ℕ) :
    (∑ p ∈ U, (mass x w p : ℝ)) = ∑ i ∈ pull x U, (w i : ℝ) := by
  have eq (p) (hp : p ∈ U) :
      ((pull x U).filter fun i => x i = p) = (univ.filter fun i => x i = p) := by
    ext i
    simp only [mem_filter, mem_pull, mem_univ, true_and]
    exact and_iff_right_of_imp (fun he => he.symm ▸ hp)
  calc
    _ = ∑ p ∈ U, ∑ i ∈ pull x U with x i = p, (w i : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [eq p hp]
      simp only [mass, Nat.cast_sum]
    _ = _ := sum_fiberwise_of_maps_to (g := x) (fun _ hi => mem_pull.mp hi) _

theorem total_mass (x : ι → ℕ) (w : ι → ℕ) :
    (∑ p ∈ bases x, (mass x w p : ℝ)) = ∑ i, (w i : ℝ) := by
  rw [pull_sum, pull_bases]

variable {t : Grouping gates (atGate x anc) L r b bound}

namespace Reserved

variable (u : Reserved t (bases x) (mass x w) k η β a)

/-- Labels used to extend the return-path network. -/
def sample := pull x u.chosen

theorem sample_size (hx : Function.Injective x) :
    (u.sample.card : ℝ) ≤ (k : ℝ)^(β + 2*η) := by
  unfold sample
  rw [pull_card hx u.sub]
  exact u.size

theorem sample_volume :
    (∑ i ∈ u.sample, (w i : ℝ)) ≤ (k : ℝ)^(1+a+β+4*η) := by
  unfold sample
  rw [← pull_sum]
  exact u.volume

theorem sample_bases : u.sample.image x = u.chosen := pull_image u.sub

theorem sample_many [DecidableEq ι] (hr : 0 < r) (y : ℕ) (hy : y ∈ t.keep) :
    (Nat.log 2 k + 1)^2 ≤ (anc y ∩ u.sample).card := by
  have incl : u.chosen ∩ t.pool y ⊆ (anc y ∩ u.sample).image x := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_inter.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (t.choice.restrict y hy h2)
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hi, mem_pull.mpr h1⟩)
  exact (u.many_pool hr y hy).trans ((card_le_card incl).trans card_image_le)

/-- Compatibility with the two-gate return-path construction. -/
theorem two_fans [DecidableEq ι] (hr : 0 < r) (hk : 2 ≤ Nat.log 2 k + 1)
    (y : ℕ) (hy : y ∈ t.keep) : 2*(Nat.log 2 k + 1) ≤ (anc y ∩ u.sample).card := by
  exact le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ hk) (u.sample_many hr y hy)

end Reserved

/-- Use arbitrary supplying-row labels. Their physical positions are
required to be distinct. The volume bound is stated on the rows. -/
theorem eventually_indexed (hη : 0 < η) (hs : η ≤ 1 / 10^8) (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k^3 → ∀ β : ℝ, β ≤ 4/7 →
      ∀ {I : Type*} [Fintype I] (gates : Finset ℕ) (x : I → ℕ) (anc : ℕ → Finset I),
        Function.Injective x → (∀ y ∈ gates, y ≤ n) → (∀ i, x i ≤ n) →
        (∀ y ∈ gates, ∀ i ∈ anc y, y ≠ x i) →
        (∀ y ∈ gates, degree k η β ≤ (anc y).card) →
        (Fintype.card I : ℝ) ≤ (k : ℝ)^(1 - 2*η) →
        ∀ (a : ℝ) (w : I → ℕ), (∑ i, (w i : ℝ)) ≤ 5 * (k : ℝ)^(2+a) →
        ∃ t : Grouping gates (atGate x anc) (Nat.log 2 n + 1) r (quota k η β)
          ((k : ℝ)^(β + η/4)),
          (gates.card : ℝ) ≤ (k : ℝ)^(η/10000) * t.keep.card ∧
          Nonempty (Reserved t (bases x) (mass x w) k η β a) := by
  filter_upwards [eventually_reserve hη hs hr] with k large n hn β hb I inst gates x anc
    hx hG hP hne many hq a w hw
  refine large n hn β hb gates (bases x) (atGate x anc) hG ?_ ?_ ?_ ?_ ?_ a (mass x w) ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hP i
  · intro y _
    exact image_mono x (subset_univ _)
  · intro y hy h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact hne _ hy _ hi e.symm
  · intro y hy
    rw [atGate, card_image_of_injective _ hx]
    exact many _ hy
  · rw [bases, card_image_of_injective _ hx, card_univ]
    exact hq
  · rw [total_mass]
    exact hw

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Enumerating one supplying class

Origin coordinates stay on the original track. The selected labels form
a strictly increasing embedding, so subsequent applications may index
the fields by `Fin q` and still use the old order of their parent slots.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset

variable {k r L b q m : ℕ} {η β a bound : ℝ} {gates Q D : Finset ℕ}
  {parents : ℕ → Finset ℕ} {w : ℕ → ℕ} {t : Grouping gates parents L r b bound}

/-- A single class selected from eligible rows. -/
structure Supply (t : Grouping gates parents L r b bound) (D : Finset ℕ) (q : ℕ) where
  origins : Finset ℕ
  sub : origins ⊆ D
  eligible : origins ⊆ t.keep
  same : ∀ y ∈ origins, ∀ z ∈ origins, t.key y = t.key z
  e : Fin q ↪ ℕ
  inc : StrictMono e
  image : univ.image e = origins

namespace Supply

variable (s : Supply t D q)

theorem card : s.origins.card = q := by
  rw [← s.image, card_image_of_injective _ s.e.injective, card_univ, Fintype.card_fin]

theorem mem (i : Fin q) : s.e i ∈ s.origins :=
  s.image ▸ mem_image_of_mem s.e (mem_univ i)

theorem selected (i : Fin q) : s.e i ∈ D := s.sub (s.mem i)

theorem retained (i : Fin q) : s.e i ∈ t.keep := s.eligible (s.mem i)

theorem agree (i j : Fin q) : t.key (s.e i) = t.key (s.e j) :=
  s.same _ (s.mem i) _ (s.mem j)

theorem sector (i j : Fin q) :
    Split.sector t.d (s.e i) = Split.sector t.d (s.e j) :=
  t.shared (s.retained i) (s.retained j) (s.agree i j)

theorem ordered {u : Reserved t Q w k η β a} (p : Lists u m) :
    ∀ i j, i < j → ∀ y ∈ s.origins, ∀ z ∈ s.origins,
      ∀ v ∈ p.options i y, ∀ u' ∈ p.options j z, v < u' :=
  p.ordered s.eligible s.same

theorem indexed_order {u : Reserved t Q w k η β a} (p : Lists u m) :
    ∀ i j, i < j → ∀ y z : Fin q,
      ∀ v ∈ p.options i (s.e y), ∀ u' ∈ p.options j (s.e z), v < u' :=
  fun i j hij y z => s.ordered p i j hij _ (s.mem y) _ (s.mem z)

end Supply

/-- Enumerate any one of the class witnesses returned by the cardinality argument. -/
theorem Grouping.enumerate (t : Grouping gates parents L r b bound) (sub : D ⊆ t.keep)
    {E : Finset ℕ} (he : E ⊆ D) (size : E.card = q)
    (same : ∀ y ∈ E, ∀ z ∈ E, t.key y = t.key z) : Nonempty (Supply t D q) := by
  let f := E.orderEmbOfFin size
  have img : univ.image f.toEmbedding = E := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact E.orderEmbOfFin_mem size i
    · rw [card_image_of_injective _ f.toEmbedding.injective, card_univ, Fintype.card_fin, size]
  exact ⟨⟨E, he, he.trans sub, same, f.toEmbedding, f.strictMono, img⟩⟩

theorem Grouping.supply (t : Grouping gates parents L r b ((k : ℝ)^(β + η/4)))
    (hk : 1 ≤ (k : ℝ)) (sub : D ⊆ t.keep)
    (many : (k : ℝ)^(1 + β - 7*η/4) ≤ (D.card : ℝ)) :
    Nonempty (Supply t D ⌊(k : ℝ)^(1 - 2*η)⌋₊) := by
  obtain ⟨E, he, size, same⟩ := t.supplying hk sub many
  exact t.enumerate sub he size same

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Gate counts before and after the search

The common-level selection loses a power of roughly `η ξ / 2`. The
subsequent time slice keeps a third of the active labels up to rounding.
Keeping the stronger intermediate exponent `1 + β - 7 * η ξ / 4`
permits a full supplying class of `Q ξ k` rows.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Filter Real

variable {k n r b L : ℕ} {ξ β : ℝ} {gates : Finset ℕ} {parents : ℕ → Finset ℕ}

/-- All constants are paid uniformly over the search levels. -/
structure Quant (ξ : ℝ) (k : ℕ) : Prop where
  large : 1 < (k : ℝ)
  small : 0 < η ξ
  tiny : η ξ ≤ 1 / 10^8
  constants : 512 ≤ (k : ℝ)^(η ξ / 100000)
  log : ∀ n : ℕ, n ≤ k^3 → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^(η ξ / 100000)

theorem eventually_quant (lo : 0 < ξ) (hi : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Quant ξ k := by
  have ht : 0 < η ξ := by unfold η; positivity
  have hx : 0 < η ξ / 100000 := by positivity
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_power hx 512, eventually_log hx]
    with k hk hc hl
  exact ⟨by exact_mod_cast hk, ht, by unfold η; linarith, hc, hl⟩

namespace Quant

variable (s : Quant ξ k)
include s

/-- The sector step loses less than the allowed eighth of the slack. -/
theorem sector {G K : ℕ}
    (many : (k : ℝ)^(1+β-η ξ/8) ≤ (G : ℝ))
    (survive : (G : ℝ) ≤ (k : ℝ)^(η ξ/10000) * K) :
    (k : ℝ)^(1+β-η ξ/4) ≤ (K : ℝ) := by
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos (zero_lt_one.trans s.large) (η ξ/10000))
  rw [← rpow_add (zero_lt_one.trans s.large)]
  exact (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])).trans
    (many.trans survive)

/-- This includes the factor two from discarding half the gates, the
ceiling of the level parameter and the cubic logarithmic cost. -/
theorem selection_cost (hn : n ≤ k^3) :
    2 * (((128 * ⌈(k : ℝ)^(η ξ/2)⌉₊ * (Nat.log 2 n + 1)^3 : ℕ)) : ℝ) ≤
      (k : ℝ)^(3*η ξ/4) := by
  let u := η ξ / 100000
  have hp := zero_lt_one.trans s.large
  have hy : 1 ≤ (k : ℝ)^(η ξ/2) := one_le_rpow s.large.le (by linarith [s.small])
  have hc : (⌈(k : ℝ)^(η ξ/2)⌉₊ : ℝ) ≤ 2 * (k : ℝ)^(η ξ/2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (k : ℝ)^(η ξ/2) by positivity)]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ 2 * (128 * (2 * (k : ℝ)^(η ξ/2)) * ((k : ℝ)^u)^3) := by
      gcongr
      exact s.log n hn
    _ = 512 * ((k : ℝ)^(η ξ/2) * ((k : ℝ)^u)^3) := by ring
    _ ≤ (k : ℝ)^u * ((k : ℝ)^(η ξ/2) * ((k : ℝ)^u)^3) :=
      mul_le_mul_of_nonneg_right s.constants (by positivity)
    _ ≤ _ := by
      rw [← rpow_mul_natCast hp.le, ← rpow_add hp, ← rpow_add hp]
      apply rpow_le_rpow_of_exponent_le s.large.le
      unfold u
      norm_num
      linarith [s.small]

/-- Quantity of rows entering the simultaneous search. -/
theorem active {K U Y : ℕ} (hn : n ≤ k^3)
    (many : (k : ℝ)^(1+β-η ξ/4) ≤ (K : ℝ)) (half : K ≤ 2*U)
    (pick : U ≤ 128 * ⌈(k : ℝ)^(η ξ/2)⌉₊ * (Nat.log 2 n + 1)^3 * Y) :
    (k : ℝ)^(1+β-η ξ) ≤ (Y : ℝ) := by
  let c := 128 * ⌈(k : ℝ)^(η ξ/2)⌉₊ * (Nat.log 2 n + 1)^3
  have hK : K ≤ 2 * c * Y := by
    rw [Nat.mul_assoc]
    exact half.trans (Nat.mul_le_mul_left _ pick)
  have hK' : (K : ℝ) ≤ 2 * (c : ℝ) * Y := by exact_mod_cast hK
  have hp := zero_lt_one.trans s.large
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (3*η ξ/4))
  rw [← rpow_add hp, show 3*η ξ/4 + (1+β-η ξ) = 1+β-η ξ/4 by ring]
  exact many.trans (hK'.trans
    (mul_le_mul_of_nonneg_right (s.selection_cost hn) (Nat.cast_nonneg _)))

/-- The one-third retention includes the floor. The stronger exponent
pays for the `η/4` in the class bound. -/
theorem enough {Y K : ℕ} (hb : 0 ≤ β)
    (many : (k : ℝ)^(1+β-η ξ) ≤ (Y : ℝ)) (count : Y / 3 ≤ K) :
    (k : ℝ)^(1+β-7*η ξ/4) ≤ (K : ℝ) := by
  have hc : 6 ≤ (k : ℝ)^(η ξ/100000) := by linarith [s.constants]
  have hy : (6 : ℝ) ≤ Y := hc.trans ((rpow_le_rpow_of_exponent_le s.large.le
    (by linarith [s.tiny])).trans many)
  have hy' : 6 ≤ Y := by exact_mod_cast hy
  have hK : Y ≤ 6*K := by omega
  have hK' : (Y : ℝ) ≤ 6 * K := by exact_mod_cast hK
  have hp := zero_lt_one.trans s.large
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (3*η ξ/4))
  rw [← rpow_add hp, show 3*η ξ/4 + (1+β-7*η ξ/4) = 1+β-η ξ by ring]
  refine many.trans (hK'.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  exact hc.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small]))

theorem keep {Y K : ℕ} (hb : 0 ≤ β)
    (many : (k : ℝ)^(1+β-η ξ) ≤ (Y : ℝ)) (count : Y / 3 ≤ K) :
    (k : ℝ)^(1+β-2*η ξ) ≤ (K : ℝ) :=
  (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])).trans
    (s.enough hb many count)

/-- Uniform application to the `keep` set of a search solution. -/
theorem supply (t : Grouping gates parents L r b ((k : ℝ)^(β + η ξ/4)))
    {Y : ℕ} {K : Finset ℕ} (sub : K ⊆ t.keep) (hb : 0 ≤ β)
    (many : (k : ℝ)^(1+β-η ξ) ≤ (Y : ℝ)) (count : Y / 3 ≤ K.card) :
    Nonempty (Supply t K (Q ξ k)) :=
  t.supply s.large.le sub (s.enough hb many count)

/-- Combined version used after the common level and time slice. -/
theorem finish (t : Grouping gates parents L r b ((k : ℝ)^(β + η ξ/4)))
    {U Y : ℕ} {K : Finset ℕ} (sub : K ⊆ t.keep) (hb : 0 ≤ β) (hn : n ≤ k^3)
    (initial : (k : ℝ)^(1+β-η ξ/8) ≤ (gates.card : ℝ))
    (survive : (gates.card : ℝ) ≤ (k : ℝ)^(η ξ/10000) * t.keep.card)
    (half : t.keep.card ≤ 2*U)
    (pick : U ≤ 128 * ⌈(k : ℝ)^(η ξ/2)⌉₊ * (Nat.log 2 n + 1)^3 * Y)
    (count : Y / 3 ≤ K.card) :
    (k : ℝ)^(1+β-η ξ/4) ≤ (t.keep.card : ℝ) ∧
      (k : ℝ)^(1+β-η ξ) ≤ (Y : ℝ) ∧
      (k : ℝ)^(1+β-2*η ξ) ≤ (K.card : ℝ) ∧ Nonempty (Supply t K (Q ξ k)) := by
  have hm := s.sector initial survive
  have ha := s.active hn hm half pick
  exact ⟨hm,ha,s.keep hb ha count,s.supply t sub hb ha count⟩

end Quant
end LargeTransversals.Upper.Search.Parents

end

section

/-!
# The numerical reservation invariant

Only newly touched coarse blocks are charged to the new wall. Previously
sealed blocks are already included in the old wall volume. This distinction
is essential when the track is much longer than the previous wall.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Finset Filter

variable {ξ x p β : ℝ} {k C g w Z f off wall dirty anchors : ℕ}

/-- The four quantities carried into a search at exponent p. -/
structure Stock (ξ p : ℝ) (k off wall dirty anchors : ℕ) : Prop where
  off_le : (off : ℝ) ≤ (k : ℝ)^(1+a ξ+p+10*η ξ)
  wall_le : (wall : ℝ) ≤ (k : ℝ)^(1+a ξ+p+10*η ξ)
  dirty_le : (dirty : ℝ) ≤ (k : ℝ)^(p+9/10)
  anchors_le : (anchors : ℝ) ≤ (k : ℝ)^(p+1/10)

theorem Stock.zero (ξ p : ℝ) (k : ℕ) : Stock ξ p k 0 0 0 0 := by
  constructor <;> push_cast <;> positivity

/-- Uniform inequality for the successive degree exponents. -/
structure Move (ξ x p β : ℝ) : Prop where
  xlo : 0 ≤ x
  plo : 0 ≤ p
  hi : p ≤ a ξ - x
  gain : p + α₀ ξ ≤ β

theorem Move.of_jump (hξ : 0 < ξ) (tiny : ξ ≤ 1/1000)
    (hx : 0 ≤ x) (phase : p = 0 ∨ κ ξ + 3*α₀ ξ ≤ p)
    (hi : p ≤ a ξ - x) (gain : p + jump ξ p - 6*η ξ ≤ β) : Move ξ x p β := by
  have hk : 0 ≤ κ ξ := by unfold κ a; linarith
  have ha : 6*η ξ ≤ α₀ ξ := by unfold α₀ η; linarith
  have hp : 0 < α₀ ξ := by unfold α₀; positivity
  refine ⟨hx, ?_, hi, ?_⟩
  · rcases phase with h | h <;> linarith
  · unfold jump at gain
    split at gain <;> linarith

theorem Move.before {k r m : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {D X : Finset V}
    {R : Field G F D m r (logK k)} (gl : Global G F D X ξ x k)
    (lv : Level ξ x p k m r R) (gain : p + jump ξ p - 6*η ξ ≤ β) :
    Move ξ x p β :=
  of_jump gl.pos gl.small gl.xlo lv.phase lv.hi gain

/-- The overhead C bounds the extra coarse blocks of a single starting
interval, in addition to the recorded occupied receivers. -/
structure WallScale (ξ : ℝ) (k C : ℕ) : Prop extends Quant ξ k where
  overhead : (C : ℝ) ≤ (k : ℝ)^(η ξ)

theorem eventually_walls (hlo : 0 < ξ) (hhi : ξ ≤ 1/1000) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, WallScale ξ k C := by
  have he : 0 < η ξ := by unfold η; positivity
  filter_upwards [eventually_quant hlo hhi, eventually_power he C] with k q h
  exact ⟨q,h⟩

namespace WallScale

variable (s : WallScale ξ k C)
include s

theorem power : 512 ≤ (k : ℝ)^(η ξ) :=
  s.constants.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small]))

theorem grow (m : Move ξ x p β) : p + η ξ ≤ β := by
  have hp : η ξ ≤ α₀ ξ := by
    have := s.small
    unfold η α₀ at *
    linarith
  exact le_trans (add_le_add_right hp p) m.gain

/-- Three terms with one spare power of slack fit, even with a common
constant factor. -/
theorem merge {z u v w : ℝ}
    (hu : u ≤ (k : ℝ)^(z-η ξ)) (hv : v ≤ (k : ℝ)^(z-η ξ))
    (hw : w ≤ (k : ℝ)^(z-η ξ)) :
    16 * (u + v + w) ≤ (k : ℝ)^z := by
  have hp := zero_lt_one.trans s.large
  calc
    _ ≤ 512 * (k : ℝ)^(z-η ξ) := by linarith [rpow_pos_of_pos hp (z-η ξ)]
    _ ≤ (k : ℝ)^(η ξ) * (k : ℝ)^(z-η ξ) :=
      mul_le_mul_of_nonneg_right s.power (rpow_pos_of_pos hp _).le
    _ = _ := by rw [← rpow_add hp]; congr 1; ring

omit s in
/-- The physical coarse width is no larger than the current cycle length. -/
theorem width {d : ℕ} (lg : g ≤ d) (dh : (d : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000)) :
    (g : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000) :=
  (Nat.cast_le.mpr lg).trans dh

/-- Ceiling, terminal adjustment and the first interval are all paid by
one additional power of slack. -/
theorem extra (m : Move ξ x p β)
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C) :
    ((Z+1+(2*(w/g)+3) : ℕ) : ℝ) ≤ (k : ℝ)^(a ξ-x-p+5*η ξ) := by
  let e := a ξ-x-p+4*η ξ
  have hp := zero_lt_one.trans s.large
  have he : η ξ ≤ e := by unfold e; linarith [m.hi, s.small]
  have h1 := one_le_rpow s.large.le (s.small.le.trans he)
  have hc : (C : ℝ) ≤ (k : ℝ)^e :=
    s.overhead.trans (rpow_le_rpow_of_exponent_le s.large.le he)
  have hz : (Z : ℝ) ≤ (k : ℝ)^e+1 :=
    (Nat.cast_le.mpr hZ).trans (Nat.ceil_lt_add_one (rpow_pos_of_pos hp e).le).le
  calc
    _ ≤ ((Z+C : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    _ ≤ 512 * (k : ℝ)^e := by rw [Nat.cast_add]; linarith
    _ ≤ (k : ℝ)^(η ξ) * (k : ℝ)^e :=
      mul_le_mul_of_nonneg_right s.power (rpow_pos_of_pos hp _).le
    _ = _ := by rw [← rpow_add hp]; unfold e; congr 1; ring

/-- Number of new coarse blocks charged to the selected parents. -/
theorem blocks (m : Move ξ x p β)
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C) :
    ((f * (Z+1+(2*(w/g)+3)) : ℕ) : ℝ) ≤ (k : ℝ)^(β+a ξ-x-p+7*η ξ) := by
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul hf (s.extra m hZ hs) (Nat.cast_nonneg _) (by positivity)) ?_
  rw [← rpow_add (zero_lt_one.trans s.large)]
  exact le_of_eq (by congr 1; ring)

/-- Multiplying the increment by the physical width cancels x. -/
theorem vertices (m : Move ξ x p β)
    (hg : (g : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C) :
    ((f * (Z+1+(2*(w/g)+3)) * g : ℕ) : ℝ) ≤ (k : ℝ)^(1+a ξ+β+8*η ξ) := by
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul (s.blocks m hf hZ hs) hg (Nat.cast_nonneg _) (by positivity)) ?_
  rw [← rpow_add (zero_lt_one.trans s.large)]
  exact rpow_le_rpow_of_exponent_le s.large.le (by linarith [m.plo,s.small])

/-- The accumulated dirty blocks keep a fixed power gap below the new gate count. -/
theorem dirty_bound (m : Move ξ x p β)
    (h0 : (dirty : ℝ) ≤ (k : ℝ)^(p+9/10))
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C)
    {dirty' : ℕ} (le : dirty' ≤ dirty + f * (Z+1+(2*(w/g)+3))) :
    (dirty' : ℝ) ≤ (k : ℝ)^(β+9/10) := by
  have ha : a ξ ≤ 4/7 := by
    have := s.small
    unfold a η at *
    linarith
  have h := s.merge (z := β+9/10)
    (h0.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.grow m])))
    ((s.blocks m hf hZ hs).trans (rpow_le_rpow_of_exponent_le s.large.le
      (by linarith [m.xlo,m.plo,s.tiny]))) (show 0 ≤ _ by positivity)
  have hle := (Nat.cast_le (α := ℝ)).mpr le
  rw [Nat.cast_add] at hle
  linarith [Nat.cast_nonneg (α := ℝ) dirty']

/-- Even all three fixed points of each parent fit below the stronger bound. -/
theorem pins (m : Move ξ x p β)
    (h0 : (anchors : ℝ) ≤ (k : ℝ)^(p+1/10))
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    {anchors' : ℕ} (le : anchors' ≤ anchors + f) :
    3 * (anchors' : ℝ) ≤ (k : ℝ)^(β+1/10) := by
  have h := s.merge (z := β+1/10)
    (h0.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.grow m])))
    (hf.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.tiny])))
    (show 0 ≤ _ by positivity)
  have hle := (Nat.cast_le (α := ℝ)).mpr le
  rw [Nat.cast_add] at hle
  linarith [Nat.cast_nonneg (α := ℝ) anchors']

theorem wall_bound (m : Move ξ x p β)
    (h0 : (wall : ℝ) ≤ (k : ℝ)^(1+a ξ+p+10*η ξ))
    (hg : (g : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C)
    {mass wall' : ℕ} (hw : (mass : ℝ) ≤ (k : ℝ)^(1+a ξ+β+4*η ξ))
    (le : wall' ≤ wall + mass + f * (Z+1+(2*(w/g)+3)) * g) :
    (wall' : ℝ) ≤ (k : ℝ)^(1+a ξ+β+10*η ξ) := by
  have h := s.merge (z := 1+a ξ+β+10*η ξ)
    (h0.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.grow m])))
    (hw.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])))
    ((s.vertices m hg hf hZ hs).trans (rpow_le_rpow_of_exponent_le s.large.le
      (by linarith [s.small])))
  have hle := (Nat.cast_le (α := ℝ)).mpr le
  rw [Nat.cast_add, Nat.cast_add] at hle
  linarith [Nat.cast_nonneg (α := ℝ) wall']

end WallScale

end LargeTransversals.Upper.Search.Parents

end

section

noncomputable section

/-!
# The depth and the cost of a search

The gain in the exponent is bounded below independently of the chosen
class. Consequently it suffices to reserve a fixed number of generations.
Physical paths back to the original cycle are charged once per generation.
-/

namespace LargeTransversals.Upper.Search.Schedule

open Finset Filter SimpleGraph

variable {ξ x p β : ℝ} {k M j c T : ℕ}

def scale (M : ℕ) := 10000*(M+1)
def unitCost (k : ℕ) := k / logK k ^ 6
def spent (k j : ℕ) := (2*j+1)*unitCost k

theorem large_scale (M : ℕ) : 10000 ≤ scale M := by unfold scale; omega

theorem depth (pos : 0 < ξ) : ∃ M : ℕ, 1 < (M : ℝ) * α₀ ξ := by
  have hp : 0 < α₀ ξ := by unfold α₀; positivity
  obtain ⟨M,h⟩ := exists_nat_gt (1 / α₀ ξ)
  exact ⟨M,(div_lt_iff₀ hp).mp h⟩

theorem positive_phase (pos : 0 < ξ)
    (mode : p = 0 ∨ κ ξ + 3 * α₀ ξ ≤ p)
    (gain : p + jump ξ p - 6 * η ξ ≤ β) : κ ξ + 3 * α₀ ξ ≤ β := by
  have le : 6 * η ξ ≤ α₀ ξ := by unfold η α₀; linarith
  have hp : 0 < α₀ ξ := by unfold α₀; positivity
  by_cases h : p = 0
  · subst p
    rw [jump,ite_eq_left rfl] at gain
    linarith
  · rw [jump,ite_eq_right h] at gain
    linarith [mode.resolve_left h]

/-- A phase cannot advance through all the reserved generations. -/
theorem terminate (pos : 0 < ξ) (deep : 1 < (M:ℝ)*α₀ ξ)
    (P : ℕ → ℝ → Prop) (base : P 0 0)
    (hi : ∀ j ≤ M, ∀ p, P j p → p ≤ a ξ)
    (step : ∀ j < M, ∀ p, P j p → ∃ β, p + α₀ ξ ≤ β ∧ P (j+1) β) : False := by
  have inc (j : ℕ) (bound : j ≤ M) : ∃ p, (j:ℝ)*α₀ ξ ≤ p ∧ P j p := by
    induction j with
    | zero => exact ⟨0,by simp,base⟩
    | succ j ih =>
      obtain ⟨p,hp,h⟩ := ih (Nat.le_of_succ_le bound)
      obtain ⟨b,hb,h'⟩ := step j bound p h
      exact ⟨b,by push_cast; linarith,h'⟩
  obtain ⟨p,hp,h⟩ := inc M le_rfl
  have := hi M le_rfl p h
  unfold a at this
  linarith

structure Large (ξ : ℝ) (k M : ℕ) : Prop where
  huge : 10^9 * scale M ≤ k
  log : 10^7 * scale M ≤ logK k
  line : ∀ p, 0 ≤ p → maxLine ξ p k ≤ k / logK k ^ 12

theorem eventually_large (pos : 0 < ξ) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Large ξ k M := by
  have enough := ClockBill.eventually_polylog 12 2 (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (10^9 * scale M),eventually_ge_atTop
    ((2:ℕ)^(10^7 * scale M)),enough] with k huge logs extra
  have log : 10^7 * scale M ≤ logK k :=
    (Nat.le_log_of_pow_le (by decide) logs).trans (Nat.le_succ _)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := large_scale M; omega)
  have hp := zero_lt_one.trans_le hk
  refine ⟨huge,log,fun p h => ?_⟩
  have mono : (k:ℝ)^(a ξ - p + 10*η ξ) ≤ (k:ℝ)^(3/4:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hk
    unfold a η
    linarith
  have ce : (maxLine ξ p k : ℝ) ≤ (k:ℝ)^(3/4:ℝ)*2 := by
    have one := Real.one_le_rpow hk (by norm_num : (0:ℝ) ≤ 3/4)
    have e := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hp (a ξ - p + 10*η ξ)).le
    unfold maxLine
    linarith
  have bound : (maxLine ξ p k : ℝ) * (logK k : ℝ)^12 ≤ (k:ℝ) := by
    calc
      _ ≤ (k:ℝ)^(3/4:ℝ)*2 * (logK k : ℝ)^12 :=
        mul_le_mul_of_nonneg_right ce (by positivity)
      _ ≤ (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(1/4:ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left extra (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr (by exact_mod_cast bound)

theorem log_power (k : ℕ) {i j : ℕ} (h : i ≤ j) :
    k / logK k ^ j ≤ k / logK k ^ i := by
  have lp : 0 < logK k := Nat.succ_pos _
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp h)).trans (Nat.mul_div_le _ _)

namespace Large

variable (h : Large ξ k M)
include h

theorem log_min : 20 + 4*M ≤ logK k := by
  have l := h.log
  unfold scale at l
  omega

theorem spent_le (d : j ≤ M) (hc : c ≤ spent k j) : logK k ^ 5 * c ≤ k := by
  have le : c ≤ logK k * unitCost k :=
    hc.trans (Nat.mul_le_mul_right _ (by have := h.log_min; omega))
  calc
    _ ≤ logK k ^ 5 * (logK k * unitCost k) := Nat.mul_le_mul_left _ le
    _ = logK k ^ 6 * unitCost k := by rw [← mul_assoc,← pow_succ]
    _ ≤ _ := Nat.mul_div_le _ _

theorem unit_le : logK k ^ 5 * unitCost k ≤ k :=
  h.spent_le (Nat.zero_le M) (by simp [spent])

theorem bill (d : j ≤ M) (hc : c ≤ spent k j) (ht : T ≤ unitCost k) :
    2 * (c + unitCost k + T) + unitCost k ≤ k / logK k ^ 3 := by
  have le : 4*j+7 ≤ logK k := by have := h.log_min; omega
  calc
    _ ≤ (4*j+7)*unitCost k := by unfold spent at hc; nlinarith
    _ ≤ logK k * unitCost k := Nat.mul_le_mul_right _ le
    _ ≤ k / logK k ^ 5 := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr
      change logK k * unitCost k * logK k ^ 5 ≤ k
      rw [mul_comm,← mul_assoc,← pow_succ]
      exact Nat.mul_div_le _ _
    _ ≤ k / logK k ^ 3 := log_power _ (by decide)

theorem line_le (p : ℝ) (hp : 0 ≤ p) : maxLine ξ p k ≤ unitCost k :=
  (h.line p hp).trans (log_power _ (by decide))

end Large

theorem next_cost (hc : c ≤ spent k j) (ht : T ≤ unitCost k) :
    c + unitCost k + T ≤ spent k (j+1) := by
  unfold spent at *
  nlinarith

end LargeTransversals.Upper.Search.Schedule

end

end

section

/-!
# Paying a reservation bill with the selected parents

The old wall includes all old coarse blocks, so only the increment is
multiplied by the coarse width. The same comparison works for the first
generation and after reversing the track.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Real

variable {ξ x p β : ℝ} {k C g w Z f off wall dirty anchors : ℕ}
  {off' wall' dirty' anchors' fixed' d scale : ℕ}

/-- A fixed allowance works even when the start is only known to have
length at most the current circumference. -/
theorem overhead (h : g = d/(100*scale)) (hw : w ≤ d) :
    1 + (2*(w/g)+3) ≤ 400*scale + 4 := by
  by_cases hz : g = 0
  · rw [hz, Nat.div_zero]
    omega
  have hg : 0 < g := Nat.pos_of_ne_zero hz
  have hp : 0 < 100*scale := by
    by_contra! bad
    have h0 := Nat.eq_zero_of_le_zero bad
    rw [h0, Nat.div_zero] at h
    exact hz h
  have lt : d < 100*scale * (g+1) := by
    have hmod := Nat.mod_lt d hp
    have he := Nat.mod_add_div d (100*scale)
    rw [← h] at he
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have small : w/g < 200*scale := by
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    calc
      w < 100*scale * (g + 1) := hw.trans_lt lt
      _ ≤ 100*scale * (g + g) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  omega

/-- Decimal form used by the gate clearance estimate. -/
theorem Stock.dirty_gate (u : Stock ξ p k off wall dirty anchors) :
    (dirty : ℝ) ≤ (k : ℝ)^(p+0.9) := by
  rw [show (0.9 : ℝ) = 9/10 by norm_num]
  exact u.dirty_le

/-- Points in the old frame remain well below the bound allowed for
all stationary track coordinates of the new search. -/
theorem WallScale.fixed (s : WallScale ξ k C)
    (h : (fixed' : ℝ) ≤ (k : ℝ)^(β+1/10)) :
    (fixed' : ℝ) ≤ (k : ℝ)^(1+β+η ξ/5) :=
  h.trans (rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small]))

theorem WallScale.advance (s : WallScale ξ k C) (m : Move ξ x p β)
    (old : Stock ξ p k off wall dirty anchors)
    (hg : (g : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C)
    (hf : (f : ℝ) ≤ (k : ℝ)^(β+2*η ξ))
    {v : ℕ} (hw : (v : ℝ) ≤ (k : ℝ)^(1+a ξ+β+4*η ξ))
    (bill : Reserve.Bill g w Z f v dirty dirty' wall wall' anchors anchors' fixed')
    (out : off' ≤ wall') :
    Stock ξ β k off' wall' dirty' anchors' ∧ (fixed' : ℝ) ≤ (k : ℝ)^(β+1/10) := by
  have hw' := s.wall_bound m old.wall_le hg hf hZ hs hw bill.walls
  have hb' := s.dirty_bound m old.dirty_le hf hZ hs bill.blocks
  have ha' := s.pins m old.anchors_le hf bill.marks
  have ho' := (Nat.cast_le.mpr out).trans hw'
  have ha : (anchors' : ℝ) ≤ (k : ℝ)^(β+1/10) := by
    linarith [Nat.cast_nonneg (α := ℝ) anchors']
  exact ⟨⟨ho',hw',hb',ha⟩, (show (fixed' : ℝ) ≤ 3 * anchors' by
    exact_mod_cast bill.pins).trans ha'⟩

variable {ι : Type*} [Fintype ι] {pos : ι → ℕ} {anc : ℕ → Finset ι} {weight : ι → ℕ}
    {r L b : ℕ} {bound : ℝ} {gates : Finset ℕ}
    {t : Grouping gates (atGate pos anc) L r b bound}

/-- For a sample transported back to row labels, both costs in the bill
are already consequences of the weighted selection. -/
theorem WallScale.sampled (s : WallScale ξ k C) (m : Move ξ x p β)
    (old : Stock ξ p k off wall dirty anchors)
    (hg : (g : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (hs : 1 + (2*(w/g)+3) ≤ C)
    (u : Reserved t (bases pos) (mass pos weight) k (η ξ) β (a ξ))
    (inj : Function.Injective pos)
    (bill : Reserve.Bill g w Z u.sample.card (∑ i ∈ u.sample, weight i)
      dirty dirty' wall wall' anchors anchors' fixed')
    (out : off' ≤ wall') :
    Stock ξ β k off' wall' dirty' anchors' ∧ (fixed' : ℝ) ≤ (k : ℝ)^(β+1/10) := by
  refine s.advance m old hg hZ hs (u.sample_size inj) ?_ bill out
  simpa only [Nat.cast_sum] using u.sample_volume

/-- Specialization to the coarse block size used on the physical track. -/
theorem WallScale.transition (s : WallScale ξ k (400*scale+4)) (m : Move ξ x p β)
    (old : Stock ξ p k off wall dirty anchors)
    (hd : (d : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (hg : g = d/(100*scale)) (hw : w ≤ d)
    (hZ : Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    (u : Reserved t (bases pos) (mass pos weight) k (η ξ) β (a ξ))
    (inj : Function.Injective pos)
    (bill : Reserve.Bill g w Z u.sample.card (∑ i ∈ u.sample, weight i)
      dirty dirty' wall wall' anchors anchors' fixed')
    (out : off' ≤ wall') :
    Stock ξ β k off' wall' dirty' anchors' ∧ (fixed' : ℝ) ≤ (k : ℝ)^(β+1/10) := by
  have le : g ≤ d := hg.trans_le (Nat.div_le_self _ _)
  exact s.sampled m old (width le hd) hZ (Parents.overhead hg hw) u inj bill out

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# From the selected level and time slice to a new indexed row system

Each row carries its actual search label and its original physical
coordinate. The map between them can reverse the order. Only the
original coordinates are sorted. Below the middle threshold all rows
lie in one class. At and above it every surviving row is used.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset SimpleGraph Real

variable {r L b k n : ℕ} {ξ β bound : ℝ} {gates D U E : Finset ℕ}
  {parents : ℕ → Finset ℕ} {t : Grouping gates parents L r b bound} {f : ℕ → ℕ}

/-- The relation between the selected original bases and the labels used
by the search, including the two numerical regimes of `Search.Level`. -/
structure Selection (t : Grouping gates parents L r b bound) (D : Finset ℕ)
    (f : ℕ → ℕ) (ξ β : ℝ) (k : ℕ) where
  m : ℕ
  origins : Finset ℕ
  retained : origins ⊆ t.keep
  e : Fin m ↪ ℕ
  inc : StrictMono e
  image : univ.image e = origins
  index : Fin m ↪ ℕ
  mem : ∀ i, index i ∈ D
  coordinate : ∀ i, f (index i) = e i
  rowsSmall : β < a ξ / 2 → m = Q ξ k
  rowsLarge : a ξ / 2 ≤ β →
    (k:ℝ)^(1 + β - 2*η ξ) ≤ m ∧ (m:ℝ) ≤ (k:ℝ)^(1 + β + η ξ)
  same : β < a ξ / 2 → ∀ y ∈ origins, ∀ z ∈ origins, t.key y = t.key z
  full : a ξ / 2 ≤ β → origins = D.image f

namespace Selection

variable (s : Selection t D f ξ β k)

theorem origin (i : Fin s.m) : s.e i ∈ s.origins :=
  s.image ▸ mem_image_of_mem s.e (mem_univ i)

theorem card : s.origins.card = s.m := by
  rw [← s.image, card_image_of_injective _ s.e.injective, card_univ, Fintype.card_fin]

theorem sub : s.origins ⊆ D.image f := by
  intro y hy
  rw [← s.image] at hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨s.index i, s.mem i, s.coordinate i⟩

theorem ordered {Q' : Finset ℕ} {w : ℕ → ℕ} {k' m : ℕ} {η' β' a' : ℝ}
    {u : Reserved t Q' w k' η' β' a'} (p : Lists u m) (low : β < a ξ / 2) :
    ∀ i j, i < j → ∀ y ∈ s.origins, ∀ z ∈ s.origins,
      ∀ v ∈ p.options i y, ∀ u' ∈ p.options j z, v < u' :=
  p.ordered s.retained (s.same low)

include s in
theorem supply (low : β < a ξ / 2) : Nonempty (Supply t (D.image f) (Q ξ k)) := by
  rw [← s.rowsSmall low]
  exact ⟨⟨s.origins, s.sub, s.retained, s.same low, s.e, s.inc, s.image⟩⟩

private theorem lift {m : ℕ} (e : Fin m ↪ ℕ) (he : ∀ i, e i ∈ D.image f) :
    ∃ u : Fin m ↪ ℕ, (∀ i, u i ∈ D) ∧ ∀ i, f (u i) = e i := by
  choose u hu eq using fun i => mem_image.mp (he i)
  have inj : Function.Injective u := by
    intro i j hij
    exact e.injective ((eq i).symm.trans ((congrArg f hij).trans (eq j)))
  exact ⟨⟨u,inj⟩,hu,eq⟩

/-- Extracting the rows from the two cardinal bounds needs no orientation
assumption on the label-to-coordinate map. -/
theorem of_bounds (t : Grouping gates parents L r b ((k : ℝ)^(β+η ξ/4)))
    (h : Quant ξ k) (sub : D.image f ⊆ t.keep)
    (lo : (k : ℝ)^(1+β-7*η ξ/4) ≤ ((D.image f).card : ℝ))
    (hi : (gates.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/16)) :
    Nonempty (Selection t D f ξ β k) := by
  by_cases low : β < a ξ / 2
  · obtain ⟨s⟩ := t.supply h.large.le sub lo
    obtain ⟨u, hu, eq⟩ := lift s.e s.selected
    exact ⟨⟨Q ξ k, s.origins, s.eligible, s.e, s.inc, s.image, u, hu, eq,
      fun _ => rfl, fun hn => (low.not_ge hn).elim, fun _ => s.same,
      fun hn => (low.not_ge hn).elim⟩⟩
  · let A := D.image f
    let e := (A.orderEmbOfFin rfl).toEmbedding
    have he (i) : e i ∈ A := A.orderEmbOfFin_mem rfl _
    have img : univ.image e = A := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact he i
      · rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
    obtain ⟨u, hu, eq⟩ := lift e he
    refine ⟨⟨A.card, A, sub, e, (A.orderEmbOfFin rfl).strictMono, img, u, hu, eq,
      fun hn => (low hn).elim, ?_, fun hn => (low hn).elim, fun _ => rfl⟩⟩
    intro _
    have hg : (A.card : ℝ) ≤ gates.card :=
      Nat.cast_le.mpr (card_le_card (sub.trans t.choice.sub))
    constructor
    · exact (rpow_le_rpow_of_exponent_le h.large.le (by linarith [h.small])).trans lo
    · exact (hg.trans hi).trans (rpow_le_rpow_of_exponent_le h.large.le (by linarith [h.small]))

end Selection

/-- The standard reversal of the fixed track is injective on valid coordinates. -/
theorem reverse_inj {d : ℕ} (inside : ∀ i ∈ D, i ≤ d) :
    Set.InjOn (fun i => d - i) (D : Set ℕ) := by
  intro i hi j hj he
  have := inside i hi
  have := inside j hj
  change d - i = d - j at he
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Finset V} {σ : ℕ} {track : Track G P σ} {c : Grow.Config track}
  {A : Grow.State c} {F : Set (Finset V)} {rts : Count.Rates}
  {q loss volume : ℕ} {sector : ℕ → ℕ} {C : LevelCert V} {R J B : ℕ}

/-- Direct specialization to the output of `LevelPick` and `Count.Solution`.
The coordinate map `f` may be the identity or the track reversal. -/
theorem Quant.pass (h : Quant ξ k)
    (t : Grouping gates parents L r b ((k : ℝ)^(β+η ξ/4)))
    (hb : 0 ≤ β) (hn : n ≤ k^3)
    (initial : (k : ℝ)^(1+β-η ξ/8) ≤ (gates.card : ℝ))
    (upper : (gates.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/16))
    (survive : (gates.card : ℝ) ≤ (k : ℝ)^(η ξ/10000) * t.keep.card)
    (incl : U ⊆ t.keep) (half : t.keep.card ≤ 2*U.card)
    (pick : LevelPick U sector C n R J B) (hrad : R ≤ ⌈(k : ℝ)^(η ξ/2)⌉₊)
    (sol : Count.Solution A F rts q loss volume)
    (row : ∀ i ∈ c.labels, f i ∈ pick.Y) (inj : Set.InjOn f (c.labels : Set ℕ))
    (third : pick.Y.card / 3 ≤ q) :
    (k : ℝ)^(1+β-η ξ) ≤ (pick.Y.card : ℝ) ∧
      (k : ℝ)^(1+β-2*η ξ) ≤ (sol.keep.card : ℝ) ∧
      Nonempty (Selection t sol.keep f ξ β k) := by
  have retained : sol.keep ⊆ c.labels := sol.active.trans (filter_subset _ _)
  have sub : sol.keep.image f ⊆ t.keep := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact incl (pick.inside (pick.sub (row i (retained hi))))
  have act := h.active hn (h.sector initial survive) half (Y := pick.Y.card)
    (pick.many.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hrad))))
  have count := third.trans sol.enough
  refine ⟨act, h.keep hb act count, Selection.of_bounds t h sub ?_ upper⟩
  have inj' : Set.InjOn f (sol.keep : Set ℕ) :=
    fun _ hi _ hj => inj (retained hi) (retained hj)
  rw [card_image_of_injOn inj']
  exact h.enough hb act count

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# The common parent selection interface

All input positions use the original track. Uniformity of the numerical
threshold allows the gates, parent incidence lists, and exterior charges
to depend on all preceding choices.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Filter Real

variable {ξ β : ℝ} {k scale r choices m n : ℕ}

/-- Grouping, reservation and fixed lists obtained in one application. -/
structure Allocation (ξ β : ℝ) (k n r choices : ℕ) (gates : Finset ℕ)
    (x : Fin m → ℕ) (anc : ℕ → Finset (Fin m)) (w : Fin m → ℕ) where
  t : Grouping gates (atGate x anc) (Nat.log 2 n + 1) r (quota k (η ξ) β)
    ((k : ℝ)^(β+η ξ/4))
  u : Reserved t (bases x) (mass x w) k (η ξ) β (a ξ)
  lists : Lists u choices
  survive : (gates.card : ℝ) ≤ (k : ℝ)^(η ξ/10000) * t.keep.card
  lower : (k : ℝ)^(1+β-η ξ/4) ≤ (t.keep.card : ℝ)

/-- Numerical input shared by all applications of the parent procedure. -/
structure Bundle (ξ : ℝ) (k scale r choices : ℕ) : Prop extends WallScale ξ k (400*scale+4) where
  arity : 0 < r
  depth : 2 ≤ logK k
  trim : choices ≤ logK k ^ 2
  allocate : ∀ {n m : ℕ} {β : ℝ}, n ≤ k^3 → β ≤ 4/7 →
    ∀ (gates : Finset ℕ) (x : Fin m → ℕ) (anc : ℕ → Finset (Fin m)) (w : Fin m → ℕ),
      Function.Injective x → (∀ y ∈ gates, y ≤ n) → (∀ i, x i ≤ n) →
      (∀ y ∈ gates, ∀ i ∈ anc y, y ≠ x i) →
      (∀ y ∈ gates, Delta ξ β k ≤ (anc y).card) →
      m ≤ Q ξ k → (∑ i, (w i : ℝ)) ≤ 5 * (k : ℝ)^(2 + a ξ) →
      (k : ℝ)^(1 + β - η ξ/8) ≤ gates.card →
      Nonempty (Allocation ξ β k n r choices gates x anc w)

theorem eventually_logK (c : ℕ) : ∀ᶠ k : ℕ in atTop, c ≤ logK k := by
  filter_upwards [eventually_ge_atTop (2^c)] with k h
  have he : k < 2^(logK k) := Nat.lt_pow_succ_log_self (by decide) _
  by_contra! bad
  exact he.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) bad.le).trans h)

/-- One sufficiently large `k` works for the entire iteration. -/
theorem eventually_bundle (lo : 0 < ξ) (hi : ξ ≤ 1/1000)
    (scale r choices : ℕ) (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, Bundle ξ k scale r choices := by
  have hp : 0 < η ξ := by unfold η; positivity
  have hs : η ξ ≤ 1 / 10^8 := by unfold η; linarith
  filter_upwards [eventually_walls lo hi (400*scale+4),
    eventually_logK 2, eventually_logK choices,
    eventually_indexed.{0} hp hs hr] with k wall h2 hc plans
  have trim : choices ≤ logK k ^ 2 := by
    rw [sq]
    exact hc.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨wall, hr, h2, trim, ?_⟩
  intro n m β hn hb gates x anc w inj hG hP hne many hq hw hraw
  have hq' : (Fintype.card (Fin m) : ℝ) ≤ (k : ℝ)^(1 - 2*η ξ) := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hq).trans (Nat.floor_le (by positivity))
  obtain ⟨t, surv, ⟨u⟩⟩ := plans n hn β hb gates x anc inj hG hP hne many hq'
    (a ξ) w hw
  obtain ⟨lists⟩ := u.trim trim
  exact ⟨⟨t,u,lists,surv,wall.sector hraw surv⟩⟩

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Reservation invariant on the actual original track

The wall and the count of its coarse blocks are determined before any
choice of a surviving gate set. This permits their use in clearing gates
and proving that the next frame is free.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset SimpleGraph Filter Reserve Inherit

variable {ξ x p β : ℝ} {k scale r choices m g d cap w σ n : ℕ}
  {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
  {base : Track G P σ} {S : Frame base}

/-- The specialization to the arity used by inherited substitutions. -/
theorem eventually_scene (lo : 0 < ξ) (hi : ξ ≤ 1/1000) (scale M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Bundle ξ k scale (Inherit.width M) (Inherit.choices M) := by
  apply eventually_bundle lo hi
  unfold Inherit.width Inherit.allowance
  positivity

/-- The four bounds evaluated on a concrete inherited frame. -/
abbrev FrameStock (ξ p : ℝ) (k g : ℕ) (S : Frame base) :=
  Stock ξ p k (S.reserve \ P).card S.reserve.card
    (blocks base g S.reserve).card S.anchors.card

theorem FrameStock.empty (hr : S.reserve = ∅) (ha : S.anchors = ∅) :
    FrameStock ξ p k g S := by
  unfold FrameStock
  simpa [hr,ha,Reserve.blocks] using Stock.zero ξ p k

/-- Before the next frame has been chosen, the new wall is already paid for. -/
structure Paid (ξ β : ℝ) (k g : ℕ) (base : Track G P σ)
    (wall : Finset V) (anchors : Finset Band) : Prop where
  stock : Stock ξ β k (wall \ P).card wall.card (blocks base g wall).card anchors.card
  marks : ((3 * anchors.card : ℕ) : ℝ) ≤ (k : ℝ)^(β+1/10)

theorem Paid.dirty {wall : Finset V} {anchors : Finset Band}
    (paid : Paid ξ β k g base wall anchors) :
    ((blocks base g wall).card : ℝ) ≤ (k : ℝ)^(β+0.9) :=
  paid.stock.dirty_gate

theorem Paid.reverse_dirty {wall : Finset V} {anchors : Finset Band}
    (paid : Paid ξ β k g base wall anchors) :
    ((blocks base.reverse g wall).card : ℝ) ≤ (k : ℝ)^(β+0.9) := by
  rw [blocks_reverse_card]
  exact paid.dirty

variable {s : Scene base S m g d cap w} {F : Finset (Fin m)}

theorem Paid.next (paid : Paid ξ β k g base (s.wall F) (s.anchors F))
    (T : Finset ℕ) (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F) :
    FrameStock ξ β k g (s.next F T valid free) :=
  paid.stock

theorem Paid.fixed (paid : Paid ξ β k g base (s.wall F) (s.anchors F))
    (T : Finset ℕ) (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F) (rev : Bool) :
    ((Reserve.fixed (s.next F T valid free) rev).card : ℝ) ≤ (k : ℝ)^(β+1/10) :=
  (Nat.cast_le.mpr (fixed_card _ _)).trans paid.marks

theorem Paid.newFixed (paid : Paid ξ β k g base (s.wall F) (s.anchors F)) (rev : Bool) :
    ((s.newFixed F rev).card : ℝ) ≤ (k : ℝ)^(β+1/10) :=
  paid.fixed ∅ (by simp) (by simp) rev

/-- Apply the sampled reservation without introducing any prospective
next-generation frame or a freeness assumption for it. -/
theorem Bundle.pay (q : Bundle ξ k scale r choices) (mv : Move ξ x p β)
    (s : Scene base S m g d cap w) (old : FrameStock ξ p k g S)
    (hd : (d : ℝ) ≤ (k : ℝ)^(1+x+η ξ/5000))
    (pos : 0 < g) (hg : g = d/(100*scale)) (hw : w ≤ d)
    (hZ : s.C.Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊)
    {gates : Finset ℕ} {anc : ℕ → Finset (Fin m)}
    (u : Allocation ξ β k n r choices gates s.pos anc s.weight) :
    Paid ξ β k g base (s.wall u.u.sample) (s.anchors u.u.sample) := by
  let F := u.u.sample
  have bill : Reserve.Bill g w s.C.Z F.card (∑ i ∈ F, s.weight i)
      (blocks base g S.reserve).card (blocks base g (s.wall F)).card
      S.reserve.card (s.wall F).card S.anchors.card (s.anchors F).card
      (3 * (s.anchors F).card) :=
    ⟨s.wall_blocks F, s.wall_volume pos F, s.anchor_count F, le_rfl⟩
  have out : (s.wall F \ P).card ≤ (s.wall F).card := card_le_card sdiff_subset
  obtain ⟨cnt, pins⟩ := q.transition mv old hd hg hw hZ u.u s.pos_injective bill out
  exact ⟨cnt,pins⟩

end LargeTransversals.Upper.Search.Parents

end
