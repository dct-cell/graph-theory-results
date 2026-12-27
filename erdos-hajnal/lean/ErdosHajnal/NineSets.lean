module

public import ErdosHajnal.Parameters
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

/-!
# The choice of the sets `K(S)` in the proof of Lemma 4.3

The Chernoff bound is proved by counting. Give a choice of the sets `K(S)` the weight `2 ^ (-h)`,
where `h` is the number of `J` with `K(I ∪ J) = J`.
-/

@[expose] public section

open Finset

namespace ErdosHajnal

variable {d : ℕ}

/-- The nine-element sets `J ⊆ A` with `K(I ∪ J) = J`. The family `F` of the paper consists of the
sets `I ∪ J`. -/
def family (K : Finset (Fin d) → Finset (Fin d)) (I A : Finset (Fin d)) :
    Finset (Finset (Fin d)) :=
  (A.powersetCard 9).filter fun J => K (I ∪ J) = J

/-- The possible sets `K(S)`. -/
def options (S : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  if 9 ≤ #S then S.powersetCard 9 else {∅}

theorem options_eq {S : Finset (Fin d)} (h : 9 ≤ #S) : options S = S.powersetCard 9 :=
  ite_eq_left h

/-- All choices of the sets `K(S)`. -/
def choices (d : ℕ) : Finset (Finset (Fin d) → Finset (Fin d)) := Fintype.piFinset options

theorem choices_nonempty : (choices d).Nonempty := by
  refine Fintype.piFinset_nonempty.2 fun S => ?_
  unfold options
  split_ifs with h
  · exact powersetCard_nonempty.2 h
  · exact singleton_nonempty _

/-- The union with `I` maps the subsets of `A` injectively. -/
theorem union_injOn {I A : Finset (Fin d)} (h : Disjoint I A) {J J' : Finset (Fin d)}
    (hJ : J ⊆ A) (hJ' : J' ⊆ A) (e : I ∪ J = I ∪ J') : J = J' := by
  have key : ∀ {T : Finset (Fin d)}, T ⊆ A → (I ∪ T) \ I = T := fun hT => by
    rw [union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (h.symm.mono_left hT)
  rw [← key hJ, e, key hJ']

theorem pow_mul_add_le (x t : ℕ) : x ^ t * (x + t) ≤ x * (x + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      x ^ (t + 1) * (x + (t + 1)) = x * (x ^ t * (x + t)) + x * x ^ t := by ring
      _ ≤ x * (x * (x + 1) ^ t) + x * (x + 1) ^ t := Nat.add_le_add (Nat.mul_le_mul_left _ ih)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ x) t))
      _ = _ := by ring

/-- Few choices give a small family `F`. Here `c` is the number of nine-element subsets of a set
with `|I| + 9` elements. -/
theorem card_bad_le {I A : Finset (Fin d)} (hIA : Disjoint I A) (θ s c : ℕ)
    (hc : c = (#I + 9).choose 9) (hs : 2 * c * s ≤ #(A.powersetCard 9)) :
    #((choices d).filter fun K => #(family K I A) < θ) * 2 ^ s ≤ 2 ^ θ * #(choices d) := by
  obtain ⟨𝒥, h𝒥⟩ : ∃ 𝒥, 𝒥 = A.powersetCard 9 := ⟨_, rfl⟩
  rw [← h𝒥] at hs
  have hJA : ∀ J ∈ 𝒥, J ⊆ A ∧ #J = 9 := fun J hJ => mem_powersetCard.1 (h𝒥 ▸ hJ)
  have hc0 : 0 < c := hc ▸ Nat.choose_pos (by omega)
  let 𝒮 := 𝒥.image (I ∪ ·)
  have hinj : Set.InjOn (I ∪ ·) (𝒥 : Set (Finset (Fin d))) := fun J hJ J' hJ' e =>
    union_injOn hIA (hJA J hJ).1 (hJA J' hJ').1 e
  have hcard𝒮 : #𝒮 = #𝒥 := card_image_of_injOn hinj
  have hsd : ∀ J ∈ 𝒥, (I ∪ J) \ I = J := fun J hJ => by
    rw [union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (hIA.symm.mono_left (hJA J hJ).1)
  have hS : ∀ S ∈ 𝒮, #(options S) = c ∧ S \ I ∈ options S := by
    intro S hS
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hS
    have h1 : #(I ∪ J) = #I + 9 := by
      rw [card_union_of_disjoint (hIA.mono_right (hJA J hJ).1), (hJA J hJ).2]
    rw [options_eq (by omega), card_powersetCard, h1, hsd J hJ]
    exact ⟨hc.symm, mem_powersetCard.2 ⟨subset_union_right, (hJA J hJ).2⟩⟩
  -- the weights
  let w (S k : Finset (Fin d)) : ℕ := if S ∈ 𝒮 then (if k = S \ I then 1 else 2) else 1
  have hsum : ∀ S, c * ∑ k ∈ options S, w S k =
      (if S ∈ 𝒮 then 2 * c - 1 else c) * #(options S) := by
    intro S
    by_cases hS' : S ∈ 𝒮
    · obtain ⟨h1, h2⟩ := hS S hS'
      have h3 : ∑ k ∈ options S, w S k = 2 * c - 1 := by
        simp only [w, ite_eq_left hS']
        rw [← add_sum_erase _ _ h2, ite_eq_left rfl, sum_congr rfl fun k hk =>
          (ite_eq_right (ne_of_mem_erase hk) : (if k = S \ I then 1 else 2) = 2),
          sum_const, card_erase_of_mem h2, h1, smul_eq_mul]
        omega
      rw [h3, ite_eq_left hS', h1, Nat.mul_comm]
    · simp [w, hS']
  have hweight : ∀ K : Finset (Fin d) → Finset (Fin d),
      2 ^ #𝒥 ≤ 2 ^ #(family K I A) * ∏ S, w S (K S) := by
    intro K
    have h1 : ∏ S, w S (K S) = ∏ J ∈ 𝒥, if K (I ∪ J) = J then 1 else 2 := by
      have h2 : ∏ S, w S (K S) = ∏ S ∈ 𝒮, if K S = S \ I then 1 else 2 := by
        rw [← prod_subset (subset_univ 𝒮) fun S _ h => ite_eq_right h]
        exact prod_congr rfl fun S h => ite_eq_left h
      rw [h2, prod_image hinj]
      exact prod_congr rfl fun J hJ => by rw [hsd J hJ]
    rw [h1, prod_ite, prod_const_one, one_mul, prod_const, ← pow_add, family, ← h𝒥,
      card_filter_add_card_filter_not]
  have htotal : c ^ #𝒥 * ∑ K ∈ choices d, ∏ S, w S (K S) = (2 * c - 1) ^ #𝒥 * #(choices d) := by
    have hprod : ∀ x : ℕ, ∏ S : Finset (Fin d), (if S ∈ 𝒮 then x else c) =
        x ^ #𝒥 * c ^ #(univ \ 𝒮) := by
      intro x
      rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hcard𝒮,
        ← sdiff_eq_filter]
    have h1 : ∑ K ∈ choices d, ∏ S, w S (K S) = ∏ S, ∑ k ∈ options S, w S k :=
      (prod_univ_sum options w).symm
    refine Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hc0 (n := #(univ \ 𝒮))) ?_
    calc
      _ = (∏ S : Finset (Fin d), if S ∈ 𝒮 then c else c) * ∏ S, ∑ k ∈ options S, w S k := by
        rw [hprod, h1]; ring
      _ = ∏ S, (if S ∈ 𝒮 then 2 * c - 1 else c) * #(options S) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun S _ => by rw [ite_self, hsum]
      _ = _ := by
        rw [prod_mul_distrib, hprod, choices, Fintype.card_piFinset]; ring
  -- `(1 - 1 / (2c)) ^ N ≤ 2 ^ (-s)`
  have hpow : 2 ^ s * (2 * c - 1) ^ #𝒥 ≤ (2 * c) ^ #𝒥 := by
    have h1 : 2 * (2 * c - 1) ^ (2 * c) ≤ (2 * c) ^ (2 * c) := by
      obtain ⟨x, hx⟩ : ∃ x, 2 * c = x + 1 := ⟨2 * c - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel]
      refine Nat.le_of_mul_le_mul_left (c := x) ?_ (by omega)
      refine le_trans ?_ (pow_mul_add_le x (x + 1))
      rw [show x * (2 * x ^ (x + 1)) = x ^ (x + 1) * (2 * x) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs
    rw [hr, pow_add, pow_add, pow_mul _ (2 * c), pow_mul _ (2 * c)]
    calc
      _ = (2 * (2 * c - 1) ^ (2 * c)) ^ s * (2 * c - 1) ^ r := by rw [mul_pow]; ring
      _ ≤ ((2 * c) ^ (2 * c)) ^ s * (2 * c) ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨bad, hbad⟩ : ∃ bad, bad = (choices d).filter fun K => #(family K I A) < θ := ⟨_, rfl⟩
  rw [← hbad]
  have h1 : #bad * 2 ^ #𝒥 ≤ 2 ^ θ * ∑ K ∈ choices d, ∏ S, w S (K S) := by
    calc
      _ = ∑ _K ∈ bad, 2 ^ #𝒥 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ K ∈ bad, 2 ^ θ * ∏ S, w S (K S) := by
        refine sum_le_sum fun K hK => (hweight K).trans (Nat.mul_le_mul_right _ ?_)
        exact Nat.pow_le_pow_right (by norm_num) (mem_filter.1 (hbad ▸ hK)).2.le
      _ ≤ ∑ K ∈ choices d, 2 ^ θ * ∏ S, w S (K S) :=
        sum_le_sum_of_subset (hbad ▸ filter_subset _ _)
      _ = _ := (mul_sum _ _ _).symm
  refine Nat.le_of_mul_le_mul_right (c := (2 * c) ^ #𝒥) ?_ (Nat.pow_pos (by omega))
  calc
    #bad * 2 ^ s * (2 * c) ^ #𝒥 = 2 ^ s * c ^ #𝒥 * (#bad * 2 ^ #𝒥) := by rw [mul_pow]; ring
    _ ≤ 2 ^ s * c ^ #𝒥 * (2 ^ θ * ∑ K ∈ choices d, ∏ S, w S (K S)) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ θ * 2 ^ s * (c ^ #𝒥 * ∑ K ∈ choices d, ∏ S, w S (K S)) := by ring
    _ = 2 ^ θ * #(choices d) * (2 ^ s * (2 * c - 1) ^ #𝒥) := by rw [htotal]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

variable {a : ℕ}

/-- The choice of the sets `K(S)` in the proof of Lemma 4.3. The family `F` has `Ω(a^45)` sets, but
we only need that it has at least `d a^36 = 200 a^44`. -/
theorem exists_K (ha : Large a) : ∃ K : Finset (Fin (dim a)) → Finset (Fin (dim a)),
    (∀ S, 9 ≤ #S → K S ∈ S.powersetCard 9) ∧
    ∀ I A, Disjoint I A → #I ≤ 3 * a → #A = a ^ 6 → dim a * a ^ 36 ≤ #(family K I A) := by
  let pairs := (univ : Finset (Finset (Fin (dim a)) × Finset (Fin (dim a)))).filter
    fun p => Disjoint p.1 p.2 ∧ #p.1 ≤ 3 * a ∧ #p.2 = a ^ 6
  let bad (p : Finset (Fin (dim a)) × Finset (Fin (dim a))) :=
    (choices (dim a)).filter fun K => #(family K p.1 p.2) < dim a * a ^ 36
  have h1 : ∀ p ∈ pairs, #(bad p) * 2 ^ (1000 * a ^ 44) ≤
      2 ^ (dim a * a ^ 36) * #(choices (dim a)) := by
    intro p hp
    obtain ⟨-, hd, hI, hA⟩ := mem_filter.1 hp
    refine card_bad_le hd _ _ _ rfl ?_
    rw [card_powersetCard, hA]
    exact expected_le ha hI
  have h2 : #(pairs.biUnion bad) * 2 ^ (1000 * a ^ 44) <
      #(choices (dim a)) * 2 ^ (1000 * a ^ 44) := by
    calc
      _ ≤ (∑ p ∈ pairs, #(bad p)) * 2 ^ (1000 * a ^ 44) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ pairs, #(bad p) * 2 ^ (1000 * a ^ 44) := sum_mul _ _ _
      _ ≤ #pairs * (2 ^ (dim a * a ^ 36) * #(choices (dim a))) := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ h1
      _ ≤ 2 ^ dim a * 2 ^ dim a * (2 ^ (dim a * a ^ 36) * #(choices (dim a))) := by
        refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_)
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      _ = #(choices (dim a)) * 2 ^ (dim a + dim a + dim a * a ^ 36) := by
        rw [pow_add, pow_add]; ring
      _ < _ := by
        refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) ?_)
          (card_pos.2 choices_nonempty)
        have h3 : dim a * a ^ 36 = 200 * a ^ 44 := by unfold dim; ring
        have h4 : dim a ≤ 200 * a ^ 44 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha.pos (by norm_num))
        have h5 : 0 < a ^ 44 := Nat.pow_pos ha.pos
        omega
  obtain ⟨K, hK, hK'⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_right h2)
  refine ⟨K, fun S hS => options_eq hS ▸ Fintype.mem_piFinset.1 hK S, fun I A hd hI hA => ?_⟩
  by_contra! hlt
  exact hK' (mem_biUnion.2 ⟨(I, A), mem_filter.2 ⟨mem_univ _, hd, hI, hA⟩,
    mem_filter.2 ⟨hK, hlt⟩⟩)

end ErdosHajnal
