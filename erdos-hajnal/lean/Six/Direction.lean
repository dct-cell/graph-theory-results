module

public import Six.DirectionPowers
public import Six.DirectionKey
public import Six.GeometryProjection
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Uniform, symmetric direction filtering, including all arithmetic budgets. -/

@[expose] public section

namespace Six

open Finset Filter
open scoped Classical

namespace Direction

variable {P T I J Q B : Type} [Fintype P] [Fintype T] [Fintype I] [Fintype J]
    [Fintype Q] [Fintype B] [Nonempty T] [Nonempty B] {E : ℕ}

theorem exists_of_cost (U : Finset (V E)) (m t k : ℕ)
    (h₁ : (Fintype.card Q * Fintype.card Q) *
      2 ^ Fintype.card (Small (Fintype.card J * m)) < Fintype.card B ^ m)
    (h₂ : (Fintype.card Q * Fintype.card Q) *
      2 ^ Fintype.card (Large (Fintype.card J * m)) < Fintype.card B ^ m)
    (hs : t + t + t*t + t*t*t + t*t*t < k)
    (hc : KeyCost (Fintype.card P) (Fintype.card T) (Fintype.card I) (Fintype.card J)
      (Fintype.card Q) #U t (Fintype.card (Key T I B (Fintype.card J * m)))) :
    Nonempty (DirectionPolicy P T I J (V E) Q U k) := by
  classical
  obtain ⟨g,hg⟩ := exists_goodHash m h₁
  obtain ⟨h,hh⟩ := exists_goodHash m h₂
  obtain ⟨key,hneg,hrich⟩ := exists_keys U t k (Allows g h) (exists_allows m hg hh) hs hc
  refine ⟨{
    ok := fun p w => Allows g h (key p w)
    symm := ?_
    unique := ?_
    congr := ?_
    cross := ?_
    rich := hrich
  }⟩
  · intro p w a s x y he
    rw [hneg]
    exact he.symm
  · intro p w a a' s s' x y x' y' he he'
    exact he.1.symm.trans he'.1
  · intro p w a s x y x' y' he hf
    exact he.congr hf
  · intro p q w z a a' b b' s s' r r' x y x' y' u v u' v' _ hp hp' hq hq'
    exact Allows.cross hp hp' hq hq'

end Direction

open Direction

theorem DirectionPolicy.weaken {P T I J W Q : Type} [AddCommGroup W]
    {U : Finset W} {k k' : ℕ} (π : DirectionPolicy P T I J W Q U k)
    (h : k ≤ k') : Nonempty (DirectionPolicy P T I J W Q U k') :=
  ⟨{ ok := π.ok, symm := π.symm, unique := π.unique, congr := π.congr,
     cross := π.cross, rich := fun p t s X f hs hk => π.rich p t s X f hs (h.trans hk) }⟩

private theorem hash_bound {r E m : ℕ} (he : 0 < E) (hr : 2 ^ m < r) :
    (r ^ E * r ^ E) * 2 ^ m < r ^ (3*E) := by
  have hp : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have hm := lt_of_lt_of_le hr (Nat.le_self_pow (Nat.ne_of_gt he) r)
  calc
    _ < (r ^ E * r ^ E) * r ^ E := Nat.mul_lt_mul_of_pos_left hm (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- The number of palette entries is fixed before sending r to infinity. -/
theorem direction_exists (P T I J : Type)
    [Fintype P] [Fintype T] [Fintype I] [Fintype J] [Nonempty T]
    {D E e : ℕ} (hE : E = 1000 * D * e) (hi : Fintype.card I + 1 ≤ D*e) :
    ∀ᶠ r : ℕ in atTop, Nonempty (DirectionPolicy P T I J (Geo.Dir E) (Geo.Grid E r)
      (Geo.pivots D E r) (r ^ (20 * D * e))) := by
  classical
  have hde : 0 < D * e := by omega
  have he : 0 < E := by rw [hE, Nat.mul_assoc]; exact Nat.mul_pos (by decide) hde
  let k := Fintype.card J * (3 * E)
  let a := Fintype.card (Small k)
  let b := Fintype.card (Large k)
  let c := E * (Fintype.card I + 2 * Fintype.card J + 6) + 1
  let c₀ := Fintype.card T * a * b * c
  filter_upwards [eventually_ge_atTop 6, eventually_ge_atTop D, eventually_ge_atTop (Fintype.card P),
    eventually_ge_atTop (Fintype.card T), eventually_gt_atTop (2^a), eventually_gt_atTop (2^b),
    eventually_ge_atTop c₀] with r hr hd hp ht ha hb hc
  have hr₀ : 0 < r := by omega
  have hr₁ : r ≤ r ^ E := Nat.le_self_pow (by omega) _
  let : Nonempty (Fin r) := ⟨⟨0,hr₀⟩⟩
  refine exists_of_cost (B := Fin r) (Geo.pivots D E r) (3*E)
    (r ^ (5 * (D * e))) (r^(20 * D * e)) ?_ ?_ ?_ ?_
  · rw [Geo.grid_card, Fintype.card_fin r]
    exact hash_bound he (show 2^a < r by omega)
  · rw [Geo.grid_card, Fintype.card_fin r]
    exact hash_bound he (show 2^b < r by omega)
  · rw [Nat.mul_assoc 20 D]
    exact sides_fit (by omega) hde
  · rw [Geo.grid_card]
    refine keyCost_of_powers (r := r) (E := E) (by omega) Fintype.card_pos (by positivity)
      (hp.trans hr₁) (ht.trans hr₁) ?_ ?_
    · refine (Geo.pivots_card_le D E r).trans ?_
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    · let z := Fintype.card (Key T I (Fin r) k)
      have hz : z = Fintype.card T * (a * (b * (r ^ Fintype.card I * r ^ Fintype.card I))) := by
        simp only [z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,a,b]
      change r * z * c ≤ r ^ (5 * (D * e))
      calc
        _ = r * c₀ * (r ^ Fintype.card I * r ^ Fintype.card I) := by
          rw [hz]
          unfold c₀
          ring
        _ ≤ r * r * (r ^ Fintype.card I * r ^ Fintype.card I) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hc)
        _ = r ^ (2 + (Fintype.card I + Fintype.card I)) := by rw [pow_add,pow_two,pow_add]
        _ ≤ _ := Nat.pow_le_pow_right hr₀ (by omega)

/-- A version using the same threshold as the coloured graph marker. -/
theorem direction_exists_marker (P T I J : Type)
    [Fintype P] [Fintype T] [Fintype I] [Fintype J] [Nonempty T]
    {D E e : ℕ} (hE : E = 1000 * D * e) (hi : Fintype.card I + 1 ≤ D*e) :
    ∀ᶠ r : ℕ in atTop, Nonempty (DirectionPolicy P T I J (Geo.Dir E) (Geo.Grid E r)
      (Geo.pivots D E r) (r ^ (50 * D * e))) := by
  filter_upwards [direction_exists P T I J hE hi, eventually_ge_atTop 1] with r h hr
  exact h.elim fun π => π.weaken (Nat.pow_le_pow_right hr
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

end Six
