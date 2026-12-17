module

public import LPTLCT.Upper.Physical.Lines
public import LPTLCT.Upper.Search.RamseyTrim

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-- The factor four from separating the starts, and one binary degree range. -/
def classLoss (k : ℕ) : ℕ := 4 * (4 * Search.logK k)

end LargeTransversals.Upper.Physical

end

end

section

namespace LargeTransversals.Upper.Physical
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-!
# Uniform bounds for the physical argument

Our exponents can vary with the underlying graph. All losses from constant
factors and from rounding will be charged to the single margin sl ξ.
The inequalities about the discrete parameters have integer conclusions.
-/

namespace Rate

def sl (ξ : ℝ) := η ξ / 100

structure Large (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  base : 1 < (k:ℝ)
  logs : ∀ n : ℕ, n ≤ k^3 → (logK n : ℝ) ≤ (k:ℝ)^sl ξ
  constants : (10:ℝ)^40 ≤ (k:ℝ)^sl ξ
  lower : 10^6 ≤ logK k

variable {ξ x y z p q : ℝ} {k m n d : ℕ}

theorem eventually_large (h : 0 < ξ) (hi : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Large ξ k := by
  have pos : 0 < sl ξ := by unfold sl η; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^((10:ℕ)^6)),
    Search.Parents.eventually_log pos, Search.Parents.eventually_power pos (10^40)] with k hk size logs c
  exact ⟨h,hi,by exact_mod_cast hk,logs,c,
    Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) size)⟩

def UB (k m : ℕ) (x : ℝ) : Prop := (m:ℝ) ≤ (k:ℝ)^x
def LB (k m : ℕ) (x : ℝ) : Prop := (k:ℝ)^x ≤ (m:ℝ)

lemma LB.val (h : LB k m x) : (k:ℝ)^x ≤ (m:ℝ) := h
lemma UB.val (h : UB k m x) : (m:ℝ) ≤ (k:ℝ)^x := h
lemma LB.enlarge (h : LB k m x) (eq : m ≤ n) : LB k n x :=
  h.val.trans (by exact_mod_cast eq)
lemma UB.shrink (h : UB k m x) (eq : n ≤ m) : UB k n x :=
  le_trans (by exact_mod_cast eq : (n:ℝ) ≤ m) h.val

lemma Large.one (g : Large ξ k) : (1:ℝ) ≤ k := g.base.le
lemma Large.kpos (g : Large ξ k) : (0:ℝ) < k := zero_lt_one.trans g.base
lemma Large.k2 (g : Large ξ k) : 2 ≤ k := by exact_mod_cast g.base
lemma Large.ηpos (g : Large ξ k) : 0 < η ξ := by have := g.pos; unfold η; positivity
lemma Large.slpos (g : Large ξ k) : 0 < sl ξ := by have := g.ηpos; unfold sl; positivity
lemma Large.constant (g : Large ξ k) (m : ℕ) (hm : m ≤ 10^40) : UB k m (sl ξ) :=
  le_trans (by exact_mod_cast hm : (m:ℝ) ≤ 10^40) g.constants
lemma Large.log_le (g : Large ξ k) : UB k (logK k) (sl ξ) :=
  g.logs _ (Nat.le_self_pow (by decide) _)
lemma Large.own (g : Large ξ k) : UB k k 1 ∧ LB k k 1 := by
  have _ := g.base
  simp [UB,LB]

lemma UB.mono (h : UB k m x) (g : Large ξ k) (le : x ≤ y) : UB k m y :=
  h.val.trans (rpow_le_rpow_of_exponent_le g.one le)

lemma LB.mono (h : LB k m x) (g : Large ξ k) (le : y ≤ x) : LB k m y :=
  (rpow_le_rpow_of_exponent_le g.one le).trans h.val

lemma LB.pos (h : LB k m x) (g : Large ξ k) : 0 < m := by
  exact_mod_cast (rpow_pos_of_pos g.kpos _).trans_le h.val

lemma UB.mul (a : UB k m x) (b : UB k n y) (g : Large ξ k) : UB k (m*n) (x+y) := by
  rw [UB,Nat.cast_mul,rpow_add g.kpos]
  exact mul_le_mul a.val b.val (Nat.cast_nonneg _) (rpow_pos_of_pos g.kpos _).le

lemma LB.mul (a : LB k m x) (b : LB k n y) (g : Large ξ k) : LB k (m*n) (x+y) := by
  rw [LB,Nat.cast_mul,rpow_add g.kpos]
  exact mul_le_mul a.val b.val (rpow_pos_of_pos g.kpos _).le (Nat.cast_nonneg _)

lemma UB.power (a : UB k m x) (n : ℕ) : UB k (m^n) (x*n) := by
  rw [UB,Nat.cast_pow,rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) a.val n

lemma LB.power (a : LB k m x) (n : ℕ) : LB k (m^n) (x*n) := by
  rw [LB,Nat.cast_pow,rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (rpow_nonneg (Nat.cast_nonneg _) _) a.val n

lemma UB.le (a : UB k m x) (b : LB k n y) (g : Large ξ k) (le : x ≤ y) : m ≤ n := by
  exact_mod_cast ((a.mono g le).val.trans b.val)

lemma UB.lt (a : UB k m x) (b : LB k n y) (g : Large ξ k) (lt : x < y) : m < n := by
  exact_mod_cast ((a.val.trans_lt (rpow_lt_rpow_of_exponent_lt g.base lt)).trans_le b.val)

lemma UB.add (a : UB k m x) (b : UB k n y) (g : Large ξ k)
    (l : x + sl ξ ≤ z) (r : y + sl ξ ≤ z) : UB k (m+n) z := by
  have both : m+n ≤ 2*max m n := by omega
  have M : UB k (max m n) (z-sl ξ) := by
    unfold UB
    rw [Nat.cast_max]
    exact max_le (a.mono g (by linarith)).val (b.mono g (by linarith)).val
  exact ((g.constant 2 (by decide)).mul M g).mono g (by linarith) |>.shrink both

lemma LB.remove (h : LB k m x) (g : Large ξ k) (upper : UB k d y)
    (pos : 0 < d) (le : z + y + sl ξ ≤ x) (lo : 0 ≤ z) : LB k (m/d) z := by
  let r := (k:ℝ)^z
  have ok := one_le_rpow g.one lo
  have half := rpow_le_rpow_of_exponent_le g.one le
  rw [rpow_add g.kpos,rpow_add g.kpos] at half
  have D : (0:ℝ) < d := by exact_mod_cast pos
  have eq : ((m:ℝ)/d) < (↑(m/d) : ℝ)+1 := by
    rw [div_lt_iff₀ D]
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ m pos :
      m < (m/d+1)*d)
  have goal : r*2*(d:ℝ) ≤ m := by
    apply le_trans _ (half.trans h.val)
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left upper.val (by unfold r; positivity))
      ((by norm_num : (2:ℝ) ≤ 10^40).trans g.constants) (by positivity) (by positivity)
  have h₂ := (le_div_iff₀ D).mpr goal
  exact show r ≤ (↑(m/d) : ℝ) by change 1 ≤ r at ok; linarith

def down (k : ℕ) (x : ℝ) := ⌊(k:ℝ)^x⌋₊
def up (k : ℕ) (x : ℝ) := ⌈(k:ℝ)^x⌉₊

lemma Large.down_lo (g : Large ξ k) (h : sl ξ ≤ x) : LB k (down k x) (x-sl ξ) :=
  Search.Parents.rpow_le_floor g.one ((by norm_num : (2:ℝ) ≤ 10^40).trans g.constants) (by linarith) (by linarith)
lemma down_hi (k : ℕ) (x : ℝ) : UB k (down k x) x :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
lemma up_lo (k : ℕ) (x : ℝ) : LB k (up k x) x := Nat.le_ceil _
lemma Large.up_hi (g : Large ξ k) (h : 0 ≤ x) : UB k (up k x) (x+sl ξ) := by
  have a := one_le_rpow g.one h
  have b := Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) x)
  rw [UB,up,rpow_add g.kpos]
  have t : (2:ℝ) ≤ (k:ℝ)^(sl ξ) := (by norm_num : (2:ℝ) ≤ 10^40).trans g.constants
  linarith only [a,b,mul_le_mul_of_nonneg_left t (rpow_pos_of_pos g.kpos x).le]

end Rate
end
end LargeTransversals.Upper.Physical

end
