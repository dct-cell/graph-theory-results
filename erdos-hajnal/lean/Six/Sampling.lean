module

public import LongHoles.Sampling
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-! Sampling at the degree exponent 3h, with a loss of only two powers of m. -/

namespace Six
open Finset

private theorem pivot_block (g q : ℕ) (hq : 0 < q) :
    g * (q - 1) ^ (g * q) ≤ q ^ (g * q) := by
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
  rw [← Nat.mul_assoc, Nat.mul_comm q g]
  have h := first (q - 1) (g * q)
  rw [Nat.sub_add_cancel hq] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private theorem shrink {N m d u q : ℕ} (hq : 0 < q) (hu : 1 < u)
    (hhi : N ≤ m ^ d) :
    let ℓ := ((Nat.sqrt m+1) * q) * (2*d)
    N * (q - 1)^ℓ < u * q^ℓ := by
  let g := Nat.sqrt m + 1
  let ℓ := (g * q) * (2*d)
  have hN : N ≤ g^(2*d) := by
    rw [pow_mul]
    exact hhi.trans (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' m).le _)
  have hblock := Nat.pow_le_pow_left (pivot_block g q hq) (2*d)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hblock
  calc
    N * (q - 1)^ℓ ≤ q^ℓ := (Nat.mul_le_mul_right _ hN).trans hblock
    _ < u * q^ℓ := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hu
        (Nat.pow_pos (n := ℓ) hq)

private theorem total_budget (m d c : ℕ) (hd : 8 ≤ d) (hm : d^2 ≤ m) :
    let ℓ := ((Nat.sqrt m+1) * m^c) * (2*d)
    ℓ + (d+1)*ℓ ≤ m^(c+2) := by
  let l := Nat.sqrt m
  have hdl : d ≤ l := Nat.le_sqrt'.mpr hm
  have hd' : 4*(d+2) ≤ m := by
    have h₈ := Nat.mul_le_mul_right d hd
    rw [sq] at hm
    omega
  have hbase : (l+1)*(2*d) ≤ 4*m := by
    calc
      _ ≤ (2*l)*(2*l) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*l^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le' m)
  let ℓ := ((l+1)*m^c)*(2*d)
  calc
    ℓ + (d+1)*ℓ = ((l+1)*(2*d)) * ((d+2)*m^c) := by unfold ℓ; ring
    _ ≤ (4*m)*((d+2)*m^c) := Nat.mul_le_mul_right _ hbase
    _ = 4*(d+2)*(m*m^c) := by ring
    _ ≤ m*(m*m^c) := Nat.mul_le_mul_right _ hd'
    _ = m^(c+2) := by rw [pow_add]; ring

private theorem sampling_budget (N m a d ℓ : ℕ) (ha : 5 < a) (hd : 4*a < d)
    (hm : 1 < m) (hlo : m^(d-1) ≤ N) (hhi : N ≤ m^d)
    (hpos : 0 < ℓ) (hl : (d+1)*ℓ ≤ m^a) :
    let b := (d+1)*ℓ
    (N+1)^ℓ * (m^(d-2*a))^b * (m^a)^b < (N-b)^b := by
  let b := (d+1)*ℓ
  have hm0 : 0 < m := by omega
  have hb0 : 0 < b := Nat.mul_pos (Nat.succ_pos _) hpos
  have hN : N+1 ≤ m^(d+1) := Nat.succ_le_of_lt
    (lt_of_le_of_lt hhi (Nat.pow_lt_pow_right hm (Nat.lt_succ_self d)))
  have hf : (N+1)^ℓ ≤ m^b := by
    rw [show b = (d+1)*ℓ from rfl, pow_mul]
    exact Nat.pow_le_pow_left hN _
  have hlow : m^(d-2) ≤ N-b := by
    have hb : b ≤ m^(d-2) := hl.trans (Nat.pow_le_pow_right hm0 (by omega))
    have h2 : m^(d-2)*2 ≤ N := by
      calc
        _ ≤ m^(d-2)*m := Nat.mul_le_mul_left _ hm
        _ = m^(d-1) := by rw [← Nat.pow_succ, show (d-2).succ = d-1 by omega]
        _ ≤ _ := hlo
    omega
  calc
    _ ≤ m^b * (m^(d-2*a))^b * (m^a)^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
    _ = (m^(1+(d-2*a)+a))^b := by
      rw [Nat.pow_add m (1+_) a, Nat.pow_add m 1, Nat.pow_one, Nat.mul_pow, Nat.mul_pow]
    _ < (m^(d-2))^b := Nat.pow_lt_pow_left (Nat.pow_lt_pow_right hm (by omega)) hb0.ne'
    _ ≤ (N-b)^b := Nat.pow_le_pow_left hlow _

/-- Exact-size sample with a small independence number. -/
public theorem sample_at {V : Type*} [DecidableEq V]
    (a h d m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (ha : 3*h+5 < a) (hd : 4*a < d) (hm : d^2 ≤ m)
    (hlo : m^(d-1) ≤ W.card) (hhi : W.card ≤ m^d)
    (hmax : ∀ T ⊆ W, m^(d-2*a) ≤ T.card →
      ∃ v ∈ T, T.card ≤ m^(3*h) * (T.filter (G.Adj v)).card) :
    ∃ X ⊆ W, X.card = m^a ∧ ∀ K ⊆ X, G.IsIndepSet (K : Set V) → K.card < m^(3*h+2) := by
  let q := m^(3*h)
  let ℓ := ((Nat.sqrt m+1)*q)*(2*d)
  let b := (d+1)*ℓ
  have hdm : d ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hm
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hu : 1 < m^(d-2*a) := Nat.one_lt_pow (by omega) hm1
  have hq : 0 < q := Nat.pow_pos hm0
  have hpos : 0 < ℓ := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hq) (by omega)
  have hl : ℓ + b ≤ m^(3*h+2) := total_budget m d (3*h) (by omega) hm
  have hbn : b ≤ m^a := (le_trans (Nat.le_add_left _ _) hl).trans
    (Nat.pow_le_pow_right hm0 (by omega))
  have hn : m^a ≤ W.card := (Nat.pow_le_pow_right hm0 (by omega : a ≤ d-1)).trans hlo
  obtain ⟨X,hXW,hcard,hK⟩ := LongHoles.exists_small_indep_sample G W q (m^(d-2*a)) ℓ (m^a) b
    hbn hn hmax (shrink hq hu hhi) (sampling_budget _ _ _ _ _ (by omega) hd hm1 hlo hhi hpos hbn)
  exact ⟨X,hXW,hcard,fun K hS hI => lt_of_lt_of_le (hK K hS hI) hl⟩

end Six
