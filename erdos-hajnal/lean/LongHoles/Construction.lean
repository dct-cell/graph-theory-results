module

public import LongHoles.Clique
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

/-!
# The construction with nine-element sets

For every nine-element set `K` of coordinates, every level `i` and every coordinate `j` we have one
map from the alphabet to a grid. The output for an agreement set `S` consists of the values of all
maps whose set `K` is contained in `S` and whose level is the number of elements of `S`. The number
of all these maps is polynomial in the length of the words.
-/

@[expose] public section

namespace LongHoles.Nine

open Finset
open scoped Classical

variable {d s m p r ρ : ℕ}

/-- The nine-element sets of coordinates. -/
abbrev Key (d : ℕ) := {K : Finset (Fin d) // #K = 9}

/-- One map for every nine-element set, every level and every coordinate. -/
abbrev Maps (d s m p r : ℕ) := Key d → Fin (s + 1) → Fin d → Fin m → Fin p → Fin r

/-- The level of a set with `n` elements. -/
def level (s n : ℕ) : Fin (s + 1) := ⟨min n s, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem level_val {n : ℕ} (h : n ≤ s) : (level s n).val = n := min_eq_left h

theorem level_ne {n l : ℕ} (hn : n ≤ s) (hl : l ≤ s) (h : n ≠ l) : level s n ≠ level s l := by
  intro he
  have := congrArg Fin.val he
  rw [level_val hn, level_val hl] at this
  exact h this

theorem card_key_le (d : ℕ) : Fintype.card (Key d) ≤ d ^ 9 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

/-- The number of nine-element subsets of a set with at most `s` elements. -/
theorem card_keys_in {S : Finset (Fin d)} (hS : #S ≤ s) :
    Fintype.card {K : Key d // K.1 ⊆ S} ≤ s.choose 9 := by
  let f : {K : Key d // K.1 ⊆ S} → ↥(S.powersetCard 9) :=
    fun K => ⟨K.1.1, mem_powersetCard.mpr ⟨K.2, K.1.2⟩⟩
  have hf : Function.Injective f := by
    intro K L h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(S.powersetCard 9) => z.1) h))
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_coe, card_powersetCard]
  exact Nat.choose_le_choose _ hS

/-- Number the nine-element subsets of a set. -/
noncomputable def label (S : Finset (Fin d)) (hS : #S ≤ s) (hρ : s.choose 9 ≤ ρ) :
    {K : Key d // K.1 ⊆ S} ↪ Fin ρ :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ((card_keys_in hS).trans hρ))

/-- The output for the set `S`. Entries that do not belong to `S` are a fixed dummy `o`. -/
noncomputable def combine (g : Maps d s m p r) (o : Fin p → Fin r) (S : Set (Fin d)) (j : Fin d)
    (v : Fin m) : Key d → Fin p → Fin r :=
  fun K => if (K.1 : Set (Fin d)) ⊆ S then g K (level s S.ncard) j v else o

/-- The squared distance of two points of the grid. -/
def sqDist (x y : Fin p → Fin r) : ℕ := ∑ i, Nat.dist (x i).val (y i).val ^ 2

theorem sqDist_le (x y : Fin p → Fin r) : sqDist x y ≤ p * r ^ 2 := by
  refine (sum_le_card_nsmul _ _ (r ^ 2) ?_).trans ?_
  · intro i _
    apply Nat.pow_le_pow_left
    rw [Nat.dist_eq_max_sub_min]
    exact (Nat.sub_le _ _).trans (max_le (x i).isLt.le (y i).isLt.le)
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]

theorem sqDist_cast (x y : Fin p → Fin r) : (sqDist x y : ℝ) =
    ∑ i, (((x i).val : ℝ) - ((y i).val : ℝ)) ^ 2 := by
  rw [sqDist, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_pow]
  rcases le_total (x i).val (y i).val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_sq_comm]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

private theorem large_fiber {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → B) : ∃ K : Finset A, Fintype.card A ≤ Fintype.card B * K.card ∧
      ∀ x ∈ K, ∀ y ∈ K, f x = f y := by
  let T := fun b => univ.filter fun a => f a = b
  obtain ⟨b, -, hb⟩ := univ.exists_max_image (fun a => (T a).card) univ_nonempty
  refine ⟨T b, ?_, fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  calc
    Fintype.card A = ∑ a, (T a).card :=
      card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    _ ≤ Fintype.card B * (T b).card := sum_le_card_nsmul _ _ _ hb

/-- All distances between the values of two maps with the same set and the same level are constant
on `W`. -/
def Constant (g : Maps d s m p r) (W : Finset (Fin d → Fin m)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ K i j l,
    sqDist (g K i j (x j)) (g K i l (x l)) = sqDist (g K i j (y j)) (g K i l (y l))

theorem exists_constant (g : Maps d s m p r) :
    ∃ W : Finset (Fin d → Fin m),
      m ^ d ≤ (p * r ^ 2 + 1) ^ (d ^ 9 * ((s + 1) * (d * d))) * #W ∧ Constant g W := by
  let record : (Fin d → Fin m) → (Key d × Fin (s + 1) × Fin d × Fin d → Fin (p * r ^ 2 + 1)) :=
    fun x c => ⟨sqDist (g c.1 c.2.1 c.2.2.1 (x c.2.2.1)) (g c.1 c.2.1 c.2.2.2 (x c.2.2.2)),
      Nat.lt_succ_of_le (sqDist_le _ _)⟩
  obtain ⟨W, hW, hrec⟩ := large_fiber record
  refine ⟨W, ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hW
    refine hW.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))
    exact Nat.mul_le_mul_right _ (card_key_le d)
  · intro x hx y hy K i j l
    exact congrArg Fin.val (congrFun (hrec x hx y hy) (K, i, j, l))

/-- The word model of the construction. -/
noncomputable def model (g : Maps d s m p r) (o : Fin p → Fin r) (W : Finset (Fin d → Fin m))
    (hW : Constant g W) (hsd : s < d) :
    WordData ↥W (Fin d) (Fin m) (Key d → Fin p → Fin r) (Key d × Fin p) where
  word := Subtype.val
  valid S := 9 ≤ S.ncard ∧ S.ncard ≤ s
  outside := by
    intro S hS
    by_contra! h
    have hc := hS.2
    rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    omega
  coeff i := (i.val : ℝ) + 1
  coeff_ne _ := Nat.cast_add_one_ne_zero _
  coeff_inj _ _ h := Fin.val_injective (Nat.cast_injective (add_right_cancel h))
  vec q c := ((q c.1 c.2).val : ℝ)
  f := combine g o
  fixed := by
    intro S _ j _ l _ x y
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun K _ => ?_
    by_cases hK : (K.1 : Set (Fin d)) ⊆ S
    · simp only [combine, ite_eq_left hK]
      rw [← sqDist_cast, ← sqDist_cast]
      exact congrArg Nat.cast (hW x x.property y y.property K _ j l)
    · simp only [combine, ite_eq_right hK]

variable {g : Maps d s m p r} {o : Fin p → Fin r} {W : Finset (Fin d → Fin m)}
  {hW : Constant g W} {hsd : s < d}

theorem model_adj {x y : ↥W} (h : (model g o W hW hsd).graph.Adj x y) :
    9 ≤ ((model g o W hW hsd).agree x y).ncard ∧ ((model g o W hW hsd).agree x y).ncard ≤ s := h.1

/-- Every clique has at most `q ^ (ρ s)` vertices, where `q = r ^ p` is the size of the grid. -/
theorem cliqueNum_le (hr : 0 < r) (hρ : s.choose 9 ≤ ρ) :
    (model g o W hW hsd).graph.cliqueNum ≤ ((r ^ p) ^ ρ) ^ s := by
  let D := model g o W hW hsd
  change D.graph.cliqueNum ≤ _
  have hN : 0 < (r ^ p) ^ ρ := Nat.pow_pos (Nat.pow_pos hr)
  have : Nonempty (Fin ((r ^ p) ^ ρ)) := ⟨⟨0, hN⟩⟩
  obtain ⟨K, hK⟩ := D.graph.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  have hc := D.rules.cliqueBound (Q := Fin ((r ^ p) ^ ρ)) (b := s + 1) ?_ ?_ s hK.isClique ?_
  · simpa only [Fintype.card_fin] using hc
  · intro x y hxy
    obtain ⟨j, hj⟩ := D.outside hxy.1
    obtain ⟨c, hc⟩ := D.color _ j hj
    let S := D.agree x y
    have hS : #S.toFinset ≤ s := by
      rw [← Set.ncard_eq_toFinset_card']
      exact hxy.1.2
    have hcard : Fintype.card ({K : Key d // K.1 ⊆ S.toFinset} → Fin p → Fin r) ≤ (r ^ p) ^ ρ := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_right (Nat.pow_pos hr) ((card_keys_in hS).trans hρ)
    let e : ({K : Key d // K.1 ⊆ S.toFinset} → Fin p → Fin r) ↪ Fin ((r ^ p) ^ ρ) :=
      (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
    refine ⟨fun u => e fun K => g K.1 (level s S.ncard) j (u.1 j), ?_⟩
    intro u v huv hs he
    have he' := e.injective he
    obtain ⟨w, hw, ha⟩ := huv.2.2
    rw [hs] at ha
    apply hw
    funext c
    have h1 := ha j hj c
    have h2 : D.value (D.agree x y) v j c = D.value (D.agree x y) u j c := by
      change (((combine g o S j (v.1 j)) c.1 c.2).val : ℝ) =
        (((combine g o S j (u.1 j)) c.1 c.2).val : ℝ)
      unfold combine
      by_cases hk : (c.1.1 : Set (Fin d)) ⊆ S
      · simp only [ite_eq_left hk]
        have h3 := congrFun he' ⟨c.1, fun i hi => Set.mem_toFinset.mpr (hk hi)⟩
        exact congrArg (fun z : Fin p → Fin r => ((z c.2).val : ℝ)) h3.symm
      · simp only [ite_eq_right hk]
    rw [h2, sub_self] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (D.coeff_ne j)
  · intro x y h
    exact Nat.lt_succ_of_le h.1.2
  · intro x hx y hy hxy
    have := (hK.isClique hx hy hxy).1.1
    omega

end LongHoles.Nine
