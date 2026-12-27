module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Sampling from a graph dense on large sets

An induction on the remaining vertices bounds the number of possible terminal
sets of the Kleitman–Winston procedure. We count samples meeting any terminal set
in too many vertices by a union bound. All estimates use natural numbers.
-/

public section

open Finset

namespace LongHoles

variable {V : Type*} [DecidableEq V]

/-- A graph in which every set of size $t ≥ u$ induces maximum degree at least
$t/q$ has a family of small sets covering all but at most $\ell$
vertices of each independent set. A branch containing the pivot uses one
unit of the budget $\ell$; the other branch simply deletes the pivot. -/
theorem indep_containers (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (q u ℓ : ℕ)
    (hmax : ∀ T ⊆ S, u ≤ #T →
      ∃ v ∈ T, #T ≤ q * #(T.filter (G.Adj v)))
    (hshrink : #S * (q - 1) ^ ℓ < u * q ^ ℓ) :
    ∃ F : Finset (Finset V), #F ≤ (#S + 1) ^ ℓ ∧
      (∀ T ∈ F, #T < u) ∧
      ∀ K ⊆ S, G.IsIndepSet (K : Set V) → ∃ T ∈ F, #(K \ T) ≤ ℓ := by
  induction S using Finset.strongInductionOn generalizing ℓ with
  | _ S ih =>
    by_cases small : #S < u
    · refine ⟨{S}, ?_, ?_, ?_⟩
      · rw [card_singleton]
        exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      · simpa using small
      · intro K hK _
        exact ⟨S, mem_singleton_self _, by simp [sdiff_eq_empty_iff_subset.mpr hK]⟩
    cases ℓ with
    | zero => simp [small] at hshrink
    | succ ℓ =>
      obtain ⟨v, hv, hdeg⟩ := hmax S Subset.rfl (by omega)
      let deg (w : V) := #(S.filter (G.Adj w))
      let R := (S \ S.filter (G.Adj v)).erase v
      have hR : R ⊆ S.erase v := erase_subset_erase _ sdiff_subset
      have hcard : #R * q ≤ #S * (q - 1) := by
        have h : #R ≤ #S - deg v := by
          rw [← card_sdiff_of_subset (filter_subset (G.Adj v) S)]
          exact card_erase_le
        calc
          #R * q ≤ (#S - deg v) * q := Nat.mul_le_mul_right _ h
          _ = #S * q - q * deg v := by rw [Nat.sub_mul, Nat.mul_comm (deg v)]
          _ ≤ #S * q - #S := Nat.sub_le_sub_left hdeg _
          _ = #S * (q - 1) := by rw [Nat.mul_sub, Nat.mul_one]
      have hr : #R * (q - 1) ^ ℓ < u * q ^ ℓ := by
        apply Nat.lt_of_mul_lt_mul_right (a := q)
        calc
          #R * (q - 1) ^ ℓ * q = #R * q * (q - 1) ^ ℓ := by ring
          _ ≤ #S * (q - 1) * (q - 1) ^ ℓ := Nat.mul_le_mul_right _ hcard
          _ = #S * (q - 1) ^ (ℓ + 1) := by ring
          _ < u * q ^ (ℓ + 1) := hshrink
          _ = u * q ^ ℓ * q := by ring
      have he : #(S.erase v) * (q - 1) ^ (ℓ + 1) < u * q ^ (ℓ + 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ card_erase_le) hshrink
      have hR' : R ⊂ S := (ssubset_iff_of_subset (hR.trans (erase_subset v S))).mpr
        ⟨v, hv, fun h => notMem_erase _ _ (hR h)⟩
      obtain ⟨F, hF, hFu, hFK⟩ := ih _ (erase_ssubset hv) (ℓ + 1)
        (fun T h => hmax T (h.trans (erase_subset v S))) he
      obtain ⟨H, hH, hHu, hHK⟩ := ih R hR' ℓ
        (fun T h => hmax T (h.trans hR'.1)) hr
      refine ⟨F ∪ H, ?_, ?_, ?_⟩
      · have hr' := Nat.pow_le_pow_left
          (Nat.add_le_add_right (card_le_card hR) 1) ℓ
        rw [card_erase_add_one hv] at hF hr'
        calc
          #(F ∪ H) ≤ #F + #H := card_union_le _ _
          _ ≤ #S ^ (ℓ + 1) + #S ^ ℓ := Nat.add_le_add hF (hH.trans hr')
          _ = #S ^ ℓ * (#S + 1) := by ring
          _ ≤ (#S + 1) ^ ℓ * (#S + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
          _ = (#S + 1) ^ (ℓ + 1) := (pow_succ _ _).symm
      · intro T hT
        exact (mem_union.mp hT).elim (hFu T) (hHu T)
      · intro K hK hI
        by_cases hvK : v ∈ K
        · have hKR : K.erase v ⊆ R := by
            intro w hw
            obtain ⟨hne, hwK⟩ := mem_erase.mp hw
            exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hK hwK, fun hadj =>
              hI hvK hwK (Ne.symm hne) (mem_filter.mp hadj).2⟩⟩
          obtain ⟨T, hT, hcover⟩ := hHK (K.erase v) hKR
            (Set.Pairwise.mono (coe_subset.mpr (erase_subset v K)) hI)
          refine ⟨T, mem_union_right _ hT, ?_⟩
          have hsub : K \ T ⊆ insert v (K.erase v \ T) := by
            intro x hx
            obtain ⟨hxK, hxT⟩ := mem_sdiff.mp hx
            by_cases hxv : x = v
            · exact mem_insert.mpr (.inl hxv)
            · exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, hxK⟩, hxT⟩))
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hcover))
        · have hKe : K ⊆ S.erase v := by
            intro x hx
            exact mem_erase.mpr ⟨fun heq => hvK (heq ▸ hx), hK hx⟩
          obtain ⟨T, hT, hcover⟩ := hFK K hKe hI
          exact ⟨T, mem_union_left _ hT, hcover⟩

private theorem sample_count_lt (N n b M : ℕ) (hbn : b ≤ n) (hn : n ≤ N)
    (hsmall : M * n ^ b < (N - b) ^ b) :
    M * (N - b).choose (n - b) < N.choose n := by
  have hpos : 0 < (N - b).choose (n - b) := Nat.choose_pos (Nat.sub_le_sub_right hn _)
  apply Nat.lt_of_mul_lt_mul_right (a := n.descFactorial b)
  calc
    M * (N - b).choose (n - b) * n.descFactorial b =
        M * n.descFactorial b * (N - b).choose (n - b) := by ring
    _ ≤ M * n ^ b * (N - b).choose (n - b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    _ < (N - b) ^ b * (N - b).choose (n - b) :=
      Nat.mul_lt_mul_of_pos_right hsmall hpos
    _ ≤ N.descFactorial b * (N - b).choose (n - b) :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega : N - b ≤ N + 1 - b) b).trans
        (Nat.pow_sub_le_descFactorial _ _))
    _ = N.choose n * n.descFactorial b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.mul_assoc, ← Nat.choose_mul hbn]
      ring

/-- Sample without replacement. Every set of $b$ specified vertices occurs
in exactly $\binom{N-b}{n-b}$ candidate samples. -/
theorem exists_sparse_intersections (S : Finset V) (F : Finset (Finset V))
    (u n b : ℕ) (hsize : ∀ T ∈ F, #T < u) (hbn : b ≤ n) (hn : n ≤ #S)
    (hsmall : #F * u ^ b * n ^ b < (#S - b) ^ b) :
    ∃ X ⊆ S, #X = n ∧ ∀ T ∈ F, #(X ∩ T) < b := by
  let samples := S.powersetCard n
  let bad (B : Finset V) := samples.filter (B ⊆ ·)
  let blocks := F.biUnion fun T => (S ∩ T).powersetCard b
  have hblocks : #blocks ≤ #F * u ^ b := by
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro T hT
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left
      ((card_le_card inter_subset_right).trans (hsize T hT).le) _)
  have hbad : #(blocks.biUnion bad) ≤ #blocks * (#S - b).choose (n - b) := by
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro B hB
    obtain ⟨T, _, hBT⟩ := mem_biUnion.mp hB
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hBT
    unfold bad samples
    rw [card_filter_powersetCard_subset B S n (hsub.trans inter_subset_left) (by omega), hcard]
  have hex : #(blocks.biUnion bad) < samples.card := by
    unfold samples
    rw [card_powersetCard]
    exact lt_of_le_of_lt (hbad.trans (Nat.mul_le_mul_right _ hblocks))
      (sample_count_lt _ _ _ _ hbn hn hsmall)
  obtain ⟨X, hX, hgood⟩ := exists_mem_notMem_of_card_lt_card hex
  obtain ⟨hXS, hXn⟩ := mem_powersetCard.mp hX
  refine ⟨X, hXS, hXn, ?_⟩
  intro T hT
  apply Nat.lt_of_not_ge
  intro hbig
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq hbig
  apply hgood
  refine mem_biUnion.mpr ⟨B, ?_, mem_filter.mpr ⟨hX, hB.trans inter_subset_left⟩⟩
  exact mem_biUnion.mpr ⟨T, hT, mem_powersetCard.mpr
    ⟨hB.trans (inter_subset_inter hXS Subset.rfl), hcard⟩⟩

/-- The finite sampling criterion. No limit argument or probability measure
is needed for this formulation. -/
theorem exists_small_indep_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (q u ℓ n b : ℕ) (hbn : b ≤ n) (hn : n ≤ #S)
    (hmax : ∀ T ⊆ S, u ≤ #T → ∃ v ∈ T, #T ≤ q * #(T.filter (G.Adj v)))
    (hshrink : #S * (q - 1) ^ ℓ < u * q ^ ℓ)
    (hsmall : (#S + 1) ^ ℓ * u ^ b * n ^ b < (#S - b) ^ b) :
    ∃ X ⊆ S, #X = n ∧ ∀ K ⊆ X, G.IsIndepSet (K : Set V) → #K < ℓ + b := by
  obtain ⟨F, hF, hsize, hcover⟩ := indep_containers G S q u ℓ hmax hshrink
  obtain ⟨X, hXS, hX, hgood⟩ := exists_sparse_intersections S F u n b hsize hbn hn
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)) hsmall)
  refine ⟨X, hXS, hX, ?_⟩
  intro K hK hI
  obtain ⟨T, hT, hleft⟩ := hcover K (hK.trans hXS) hI
  have hright : #(K ∩ T) < b := lt_of_le_of_lt
    (card_le_card (inter_subset_inter hK Subset.rfl)) (hgood T hT)
  rw [← card_sdiff_add_card_inter K T]
  omega

/- A block of $mq$ successful pivots shrinks the live set by a factor
of at least $m$. This is the degree-one term in the binomial expansion. -/
private theorem pivot_block (m q : ℕ) (hq : 0 < q) :
    m * (q - 1) ^ (m * q) ≤ q ^ (m * q) := by
  have first (x t : ℕ) : t * x ^ t ≤ x * (x + 1) ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        (t + 1) * x ^ (t + 1) = t * x ^ t * x + x ^ t * x := by ring
        _ ≤ x * (x + 1) ^ t * x + (x + 1) ^ t * x := Nat.add_le_add
          (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
        _ = x * (x + 1) ^ (t + 1) := by ring
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [← Nat.mul_assoc, Nat.mul_comm q m]
  have h := first (q - 1) (m * q)
  rw [Nat.sub_add_cancel hq] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private theorem shrink_budget (N m d u : ℕ) (hm : d < m) (hu : 1 < u)
    (hhi : N ≤ m ^ d) :
    N * (m ^ 20 - 1) ^ (m ^ 22) < u * (m ^ 20) ^ (m ^ 22) := by
  have hm0 : 0 < m := by omega
  have hq : 0 < m ^ 20 := Nat.pow_pos hm0
  have hblock := Nat.pow_le_pow_left (pivot_block m (m ^ 20) hq) m
  have hexp : (m * m ^ 20) * m = m ^ 22 := by ring
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, hexp] at hblock
  have hn : N ≤ m ^ m := hhi.trans (Nat.pow_le_pow_right hm0 hm.le)
  calc
    N * (m ^ 20 - 1) ^ (m ^ 22) ≤ (m ^ 20) ^ (m ^ 22) :=
      (Nat.mul_le_mul_right _ hn).trans hblock
    _ < u * (m ^ 20) ^ (m ^ 22) := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hu
        (Nat.pow_pos (n := m ^ 22) hq)

private theorem sampling_budget (N m a d : ℕ) (ha : 100 ≤ a) (hd : 2 * a < d)
    (hm : d < m) (hlo : m ^ (d - 1) ≤ N) (hhi : N ≤ m ^ d) :
    (N + 1) ^ (m ^ 22) * (m ^ (d - 2 * a)) ^ (m ^ 23) * (m ^ a) ^ (m ^ 23)
      < (N - m ^ 23) ^ (m ^ 23) := by
  have hm1 : 1 < m := by omega
  have hm0 : 0 < m := by omega
  have hN : N + 1 ≤ m ^ m := Nat.succ_le_of_lt
    (lt_of_le_of_lt hhi (Nat.pow_lt_pow_right hm1 hm))
  have hf : (N + 1) ^ (m ^ 22) ≤ m ^ (m ^ 23) := by
    have h := Nat.pow_le_pow_left hN (m ^ 22)
    rw [← Nat.pow_mul, Nat.mul_comm m (m ^ 22), ← Nat.pow_succ] at h
    exact h
  have hl : m ^ (d - 2) ≤ N - m ^ 23 := by
    have hb : m ^ 23 ≤ m ^ (d - 2) := Nat.pow_le_pow_right hm0 (by omega)
    have h2 : m ^ (d - 2) * 2 ≤ N := by
      calc
        m ^ (d - 2) * 2 ≤ m ^ (d - 2) * m := Nat.mul_le_mul_left _ hm1
        _ = m ^ (d - 1) := by rw [← Nat.pow_succ, show (d - 2).succ = d - 1 by omega]
        _ ≤ N := hlo
    omega
  calc
    _ ≤ m ^ (m ^ 23) * (m ^ (d - 2 * a)) ^ (m ^ 23) * (m ^ a) ^ (m ^ 23) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
    _ = (m ^ (1 + (d - 2 * a) + a)) ^ (m ^ 23) := by
      rw [Nat.pow_add m (1 + _) a, Nat.pow_add m 1, Nat.pow_one, Nat.mul_pow, Nat.mul_pow]
    _ < (m ^ (d - 2)) ^ (m ^ 23) :=
      Nat.pow_lt_pow_left (Nat.pow_lt_pow_right hm1 (by omega)) (Nat.pow_pos hm0).ne'
    _ ≤ _ := Nat.pow_le_pow_left hl _

/-- The sample needed for the long-hole construction. It suffices to assume
the maximum degree condition, and the weaker order lower bound $m^{d-1}$. -/
theorem exists_erdos_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m a d : ℕ) (ha : 100 ≤ a) (hd : 2 * a < d) (hm : d < m)
    (hlo : m ^ (d - 1) ≤ #S) (hhi : #S ≤ m ^ d)
    (hmax : ∀ T ⊆ S, m ^ (d - 2 * a) ≤ #T → ∃ v ∈ T, #T ≤ m ^ 20 * #(T.filter (G.Adj v))) :
    ∃ X ⊆ S, #X = m ^ a ∧ ∀ K ⊆ X, G.IsIndepSet (K : Set V) → #K < m ^ 24 := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hu : 1 < m ^ (d - 2 * a) := Nat.one_lt_pow (by omega) hm1
  have hbn : m ^ 23 ≤ m ^ a := Nat.pow_le_pow_right hm0 (by omega)
  have hn : m ^ a ≤ #S := (Nat.pow_le_pow_right hm0 (by omega : a ≤ d - 1)).trans hlo
  obtain ⟨X, hXS, hX, hK⟩ := exists_small_indep_sample G S
    (m ^ 20) (m ^ (d - 2 * a)) (m ^ 22) (m ^ a) (m ^ 23) hbn hn hmax
    (shrink_budget #S m d _ hm hu hhi) (sampling_budget #S m a d ha hd hm hlo hhi)
  refine ⟨X, hXS, hX, ?_⟩
  intro K hsub hI
  apply lt_of_lt_of_le (hK K hsub hI)
  calc
    m ^ 22 + m ^ 23 ≤ m ^ 23 + m ^ 23 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right hm0 (by decide)) _
    _ = m ^ 23 * 2 := by ring
    _ ≤ m ^ 23 * m := Nat.mul_le_mul_left _ hm1
    _ = m ^ 24 := (Nat.pow_succ m 23).symm

end LongHoles

end
