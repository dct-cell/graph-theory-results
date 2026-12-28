module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring

/-!
# Restricting one entry of a tuple (Lemma 4.3)
-/

@[expose] public section

open Finset

namespace ErdosHajnal

variable {D : Type*} [Fintype D] [DecidableEq D] {N e : ℕ}

/-- The set `[N]^e` of integer vectors. -/
abbrev Cube (N e : ℕ) : Finset (Fin e → ℤ) := Fintype.piFinset fun _ => Icc 1 (N : ℤ)

/-- No two distinct tuples differ by the same vector at every coordinate. -/
def NoTranslates {Q : Finset (Fin e → ℤ)} (E : Finset (D → ↥Q)) : Prop :=
  ∀ u ∈ E, ∀ v ∈ E, ∀ w : Fin e → ℤ, (∀ j, (v j : Fin e → ℤ) - u j = w) → u = v

/-- The tuples in `[0, N)^D` with a zero. -/
theorem card_with_zero (N : ℕ) (hN : 0 < N) :
    #((univ : Finset (D → Fin N)).filter fun t => ∃ j, (t j : ℕ) = 0) ≤
      Fintype.card D * N ^ (Fintype.card D - 1) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hsub : ((univ : Finset (D → Fin N)).filter fun t => ∃ j, (t j : ℕ) = 0) ⊆
      (univ : Finset D).biUnion fun j =>
        Fintype.piFinset fun i => if i = j then {(0 : Fin N)} else univ := by
    intro t ht
    obtain ⟨j, hj⟩ := (mem_filter.1 ht).2
    refine mem_biUnion.2 ⟨j, mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with h
    · subst h; exact mem_singleton.2 (Fin.ext hj)
    · exact mem_univ _
  refine (card_le_card hsub).trans ?_
  rw [← card_univ (α := D)]
  refine card_biUnion_le_card_mul _ _ _ fun j _ => ?_
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j)]
  rw [ite_eq_left rfl, card_singleton, one_mul]
  refine (prod_le_pow_card _ _ N fun i hi => ?_).trans_eq ?_
  · rw [ite_eq_right (ne_of_mem_erase hi), card_univ, Fintype.card_fin]
  · rw [card_erase_of_mem (mem_univ j)]

/-- The first inequality in (11). -/
theorem card_noTranslates [Nonempty D] (hN : 0 < N) (E : Finset (D → ↥(Cube N e)))
    (hE : NoTranslates E) : #E ≤ (Fintype.card D * N ^ (Fintype.card D - 1)) ^ e := by
  -- the least value of the component `c`
  have hmin : ∀ (u : D → ↥(Cube N e)) (c : Fin e), ∃ j, ∀ i, (u j).1 c ≤ (u i).1 c := by
    intro u c
    obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => (u i).1 c) univ_nonempty
    exact ⟨j, fun i => hj i (mem_univ i)⟩
  choose μ hμ using hmin
  have hmem : ∀ (u : D → ↥(Cube N e)) (c : Fin e) (i : D), 1 ≤ (u i).1 c ∧ (u i).1 c ≤ N :=
    fun u c i => mem_Icc.1 (Fintype.mem_piFinset.1 (u i).2 c)
  -- subtract it from the other values
  let red : (D → ↥(Cube N e)) → Fin e → D → Fin N := fun u c i =>
    ⟨((u i).1 c - (u (μ u c)).1 c).toNat, by
      have h1 := hmem u c i
      have h2 := hmem u c (μ u c)
      have h3 := hμ u c i
      omega⟩
  let T := (univ : Finset (D → Fin N)).filter fun t => ∃ j, (t j : ℕ) = 0
  have hmaps : ∀ u ∈ E, red u ∈ Fintype.piFinset fun _ : Fin e => T := by
    intro u _
    refine Fintype.mem_piFinset.2 fun c => mem_filter.2 ⟨mem_univ _, μ u c, ?_⟩
    simp [red]
  refine (card_le_card_of_injOn red hmaps ?_).trans ?_
  · intro u hu v hv huv
    refine hE u hu v hv (fun c => (v (μ v c)).1 c - (u (μ u c)).1 c) fun i => funext fun c => ?_
    have h := congrArg Fin.val (congrFun (congrFun huv c) i)
    simp only [red] at h
    have h1 := hμ u c i
    have h2 := hμ v c i
    rw [Pi.sub_apply]
    omega
  · rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (card_with_zero N hN) e

variable {α : Type*} [DecidableEq α]

/-- The tuples of `E` that have the same entries as `z` except possibly at `j`. -/
def line (E : Finset (D → α)) (j : D) (z : D → α) : Finset (D → α) :=
  E.filter fun u => ∀ i, i ≠ j → u i = z i

/-- If every entry can be varied in at least `K` ways, there are at least `K ^ |D|` tuples. -/
theorem pow_le_of_lines {K : ℕ} (E : Finset (D → α)) (hE : E.Nonempty)
    (h : ∀ u ∈ E, ∀ j, K ≤ #(line E j u)) : K ^ Fintype.card D ≤ #E := by
  have key : ∀ (s : Finset D), ∀ u ∈ E, K ^ #s ≤ #(E.filter fun v => ∀ i, i ∉ s → v i = u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      rw [card_empty, pow_zero]
      exact card_pos.2 ⟨u, mem_filter.2 ⟨hu, fun _ _ => rfl⟩⟩
    | insert j s hj ih =>
      intro u hu
      rw [card_insert_of_notMem hj, pow_succ']
      have hdisj : ∀ v ∈ line E j u, ∀ w ∈ line E j u, v ≠ w →
          Disjoint (E.filter fun t => ∀ i, i ∉ s → t i = v i)
            (E.filter fun t => ∀ i, i ∉ s → t i = w i) := by
        intro v hv w hw hvw
        refine disjoint_left.2 fun t ht ht' => hvw (funext fun i => ?_)
        by_cases hij : i = j
        · subst hij
          exact ((mem_filter.1 ht).2 i hj).symm.trans ((mem_filter.1 ht').2 i hj)
        · exact ((mem_filter.1 hv).2 i hij).trans ((mem_filter.1 hw).2 i hij).symm
      calc
        K * K ^ #s ≤ #(line E j u) * K ^ #s := Nat.mul_le_mul_right _ (h u hu j)
        _ ≤ ∑ v ∈ line E j u, #(E.filter fun t => ∀ i, i ∉ s → t i = v i) := by
          exact card_nsmul_le_sum _ _ (K ^ #s) fun v hv => ih v (mem_filter.1 hv).1
        _ = #((line E j u).biUnion fun v => E.filter fun t => ∀ i, i ∉ s → t i = v i) :=
          (card_biUnion hdisj).symm
        _ ≤ _ := by
          refine card_le_card fun t ht => ?_
          obtain ⟨v, hv, ht⟩ := mem_biUnion.1 ht
          refine mem_filter.2 ⟨(mem_filter.1 ht).1, fun i hi => ?_⟩
          have hi' : i ∉ s := fun h => hi (mem_insert_of_mem h)
          have hij : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
          exact ((mem_filter.1 ht).2 i hi').trans ((mem_filter.1 hv).2 i hij)
  obtain ⟨u, hu⟩ := hE
  exact (key univ u hu).trans (card_le_card (filter_subset _ _))

/-- Assigning coordinates: remove repeatedly the tuples on a line that contains at most `k` of
them. -/
theorem exists_assignment [Nonempty D] {k : ℕ} (E : Finset (D → α))
    (h : ∀ E' ⊆ E, E'.Nonempty → ∃ j, ∃ u ∈ E', #(line E' j u) ≤ k) :
    ∃ σ : (D → α) → D, ∀ j z, #(line (E.filter fun u => σ u = j) j z) ≤ k := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary D, fun j z => by simp [line]⟩
  obtain ⟨j₀, u₀, hu₀, hk⟩ := h E Subset.rfl hne
  have hu₀L : u₀ ∈ line E j₀ u₀ := mem_filter.2 ⟨hu₀, fun _ _ => rfl⟩
  have hLE : line E j₀ u₀ ⊆ E := filter_subset _ _
  obtain ⟨σ, hσ⟩ := ih (E \ line E j₀ u₀) (sdiff_ssubset hLE ⟨u₀, hu₀L⟩)
    fun E' hE' => h E' (hE'.trans sdiff_subset)
  refine ⟨fun u => if u ∈ line E j₀ u₀ then j₀ else σ u, fun j z => ?_⟩
  by_cases hz : ∃ v ∈ line E j₀ u₀, j = j₀ ∧ ∀ i, i ≠ j → v i = z i
  · -- the line of `z` is the removed one
    obtain ⟨v, hv, rfl, hvz⟩ := hz
    refine (card_le_card fun u hu => ?_).trans hk
    obtain ⟨hu, huz⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨(mem_filter.1 hu).1, fun i hi => ?_⟩
    exact (huz i hi).trans ((hvz i hi).symm.trans ((mem_filter.1 hv).2 i hi))
  · push Not at hz
    refine (card_le_card fun u hu => ?_).trans (hσ j z)
    obtain ⟨hu, huz⟩ := mem_filter.1 hu
    obtain ⟨huE, huj⟩ := mem_filter.1 hu
    have hnot : u ∉ line E j₀ u₀ := by
      intro hL
      replace huj := (ite_eq_left hL).symm.trans huj
      obtain ⟨i, hi, hne⟩ := hz u hL huj.symm
      exact hne (huz i hi)
    replace huj := (ite_eq_right hnot).symm.trans huj
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨huE, hnot⟩, huj⟩, huz⟩

/-- The numerical part of (11), with `N = d ^ 5` and `q = N ^ e`. -/
theorem card_bound_lt {d s e K : ℕ} (hd : 2 ≤ d) (he : 0 < e) (hs : 0 < s) (hsd : s ≤ d)
    (hK : ((d ^ 5) ^ e) ^ (2 * d - 1) < K ^ (2 * d)) :
    (s * (d ^ 5) ^ (s - 1)) ^ e < K ^ s := by
  have hs5 : s ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hsd 5
  have hN : 1 < d ^ 5 := Nat.one_lt_pow (by norm_num) hd
  generalize d ^ 5 = N at *
  have h1 : ((s * N ^ (s - 1)) ^ e) ^ 5 ≤ (N ^ e) ^ (5 * s - 4) := by
    calc
      _ = (s ^ 5 * N ^ (5 * (s - 1))) ^ e := by ring
      _ ≤ (N * N ^ (5 * (s - 1))) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hs5) e
      _ = _ := by rw [show 5 * s - 4 = 5 * (s - 1) + 1 by omega]; ring
  have hq : 1 < N ^ e := Nat.one_lt_pow he.ne' hN
  generalize (s * N ^ (s - 1)) ^ e = X at *
  generalize N ^ e = q at *
  refine lt_of_pow_lt_pow_left₀ (10 * d) (Nat.zero_le _) ?_
  calc
    X ^ (10 * d) = (X ^ 5) ^ (2 * d) := by ring
    _ ≤ (q ^ (5 * s - 4)) ^ (2 * d) := Nat.pow_le_pow_left h1 _
    _ = q ^ ((5 * s - 4) * (2 * d)) := (pow_mul _ _ _).symm
    _ ≤ q ^ ((2 * d - 1) * (5 * s)) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      rw [Nat.sub_mul, Nat.sub_mul]
      have h3 : 5 * s * (2 * d) = 2 * d * (5 * s) := Nat.mul_comm _ _
      omega
    _ = (q ^ (2 * d - 1)) ^ (5 * s) := pow_mul _ _ _
    _ < (K ^ (2 * d)) ^ (5 * s) := Nat.pow_lt_pow_left hK (by omega)
    _ = (K ^ s) ^ (10 * d) := by ring

/-- **Lemma 4.3.** Here `Q = [d^5]^e`, the set `D` has at most `d` elements, and `k` is an integer
with `q^(1-1/(2d)) < k + 1`. In the paper `e = d^9`, and `k` is the integer part of
`q^(1-1/(2d))`. -/
theorem lemma_4_3 [Nonempty D] {d k : ℕ} (hd : 2 ≤ d) (he : 0 < e) (hD : Fintype.card D ≤ d)
    (hk : ((d ^ 5) ^ e) ^ (2 * d - 1) < (k + 1) ^ (2 * d)) (E : Finset (D → ↥(Cube (d ^ 5) e)))
    (hE : NoTranslates E) :
    ∃ σ : (D → ↥(Cube (d ^ 5) e)) → D, ∀ j z, #(line (E.filter fun u => σ u = j) j z) ≤ k := by
  refine exists_assignment E fun E' hE' hne => ?_
  by_contra! hall
  have h1 := pow_le_of_lines (K := k + 1) E' hne fun u hu j => hall j u hu
  have h2 := card_noTranslates (Nat.pow_pos (by omega)) E'
    fun u hu v hv => hE u (hE' hu) v (hE' hv)
  exact (h1.trans h2).not_gt (card_bound_lt hd he Fintype.card_pos hD hk)

end ErdosHajnal
