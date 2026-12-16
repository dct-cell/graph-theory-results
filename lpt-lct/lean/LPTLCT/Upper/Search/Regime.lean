module

public import LPTLCT.Upper.Search.FormGrowth
public import LPTLCT.Upper.Search.BackPaid

@[expose] public section

noncomputable section

/-!
# A common scale for the whole search

Windows, the coarse grid and the length available to replay an earlier
search are independent of the generation. All horizons are shorter than
one coarse interval, including the initial horizon.
-/

namespace LargeTransversals.Upper.Search

open Schedule SimpleGraph Finset

def mesh (M d : ℕ) := d / (100 * scale M)
def window (M d : ℕ) := d / scale M
def allowance (M d : ℕ) := 4 * window M d
def bits (k : ℕ) := 3 * logK k

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  {ξ x p : ℝ} {k M c j r : ℕ} {z : Arms G F X 0 b}

structure Regime (z : Arms G F X 0 b) (ξ x : ℝ) (k M c : ℕ) : Prop where
  global : Global G F z.d.support.toFinset X ξ x k
  standard : Standard k (scale M) b
  fit : b.Fits k (Fintype.card V) 0
  large : Schedule.Large ξ k M
  clock : ClockBill.Scale ξ k c

namespace Regime

variable (h : Regime z ξ x k M c)
include h

theorem size : 100*scale M ≤ z.d.length := by
  have huge := h.large.huge
  have lower : k/5000 ≤ z.d.length := h.standard.r.ge.trans z.toAnchored.length
  omega

theorem positive : 0 < mesh M z.d.length := by
  exact Nat.div_pos h.size (by have := large_scale M; omega)

theorem scale_le : 50 ≤ b.scale := by
  rw [h.standard.depth]
  exact le_trans (by decide) (large_scale M)

theorem lead : z.hi-z.lo ≤ window M z.d.length := by
  apply (Nat.le_div_iff_mul_le (show 0 < scale M by have := large_scale M; omega)).mpr
  rw [← h.standard.depth,mul_comm]
  exact (Nat.mul_le_mul_right _ (show b.scale ≤ 10*b.scale by omega)).trans z.pieceWidth

theorem height : z.t.p.length < 2^bits k := by
  have lt := Form.depth h.global.order_cube
  have le := card_le_univ z.P
  rw [z.t.card] at le
  exact (Nat.le_of_succ_le le).trans_lt lt

theorem time (hp : 0 ≤ p) : ClockBill.horizon ξ p k ≤ mesh M z.d.length := by
  have lo : k/5000 ≤ z.d.length := h.standard.r.ge.trans z.toAnchored.length
  have hi : k ≤ 10000*z.d.length := by
    have := h.size
    have := large_scale M
    omega
  have lb : 10000*(100*scale M) ≤ logK k ^ 12 := by
    have hk := h.large.log
    exact (show 10000*(100*scale M) ≤ logK k by omega).trans
      (Nat.le_self_pow (by decide) _)
  apply (Nat.le_div_iff_mul_le (show 0 < 100*scale M by have := large_scale M; omega)).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 10000 by decide)
  rw [mul_left_comm]
  exact ((Nat.mul_le_mul (h.clock.time p hp) lb).trans (Nat.div_mul_le_self _ _)).trans hi

omit h in
theorem compare (M d : ℕ) : 100 * mesh M d ≤ window M d := by
  apply (Nat.le_div_iff_mul_le (show 0 < scale M by have := large_scale M; omega)).mpr
  rw [mul_comm 100, mul_assoc]
  exact Nat.div_mul_le_self d (100 * scale M)

omit h in
theorem thin (M d : ℕ) : 10000 * window M d + 10000*(M*window M d) ≤ d := by
  have bound := Nat.mul_div_le d (scale M)
  unfold window
  convert bound using 1
  unfold scale
  ring

theorem window_pos : 100 ≤ window M z.d.length := by
  have := compare M z.d.length
  have := h.positive
  omega

omit h in
theorem small_cap (M d : ℕ) : 50 * allowance M d ≤ d := by
  have := thin M d
  unfold allowance
  omega

theorem gain : 4*((z.hi-z.lo)+12*M*allowance M z.d.length+
    12*allowance M z.d.length+0) < z.d.length := by
  have := h.lead
  have := h.window_pos
  have := thin M z.d.length
  unfold allowance
  rw [show 12*M*(4*window M z.d.length) = 48*(M*window M z.d.length) by ring]
  omega

theorem branch : z.hi-z.lo + (40+12*M)*allowance M z.d.length < z.d.length := by
  have := h.lead
  have := h.window_pos
  have := thin M z.d.length
  unfold allowance
  rw [show (40+12*M)*(4*window M z.d.length) =
      160*window M z.d.length + 48*(M*window M z.d.length) by ring]
  omega

theorem limit (hp : 0 ≤ p) :
    100*(ClockBill.horizon ξ p k+mesh M z.d.length+1) ≤ z.d.length := by
  have := h.time hp
  have := compare M z.d.length
  have := thin M z.d.length
  have := h.positive
  omega

theorem cover (hp : 0 ≤ p) :
    ClockBill.horizon ξ p k+window M z.d.length+2 ≤ allowance M z.d.length := by
  have := h.time hp
  have := compare M z.d.length
  have := h.window_pos
  unfold allowance
  omega

theorem spare (hp : 0 ≤ p) :
    ClockBill.horizon ξ p k+mesh M z.d.length+10 ≤ allowance M z.d.length := by
  have := h.time hp
  have := compare M z.d.length
  have := h.window_pos
  unfold allowance
  omega

theorem bill (depth : j ≤ M) (fee : r ≤ spent k j) (hp : 0 ≤ p) :
    2*(r+unitCost k+maxLine ξ p k)+unitCost k ≤ b.w :=
  (h.large.bill depth fee (h.large.line_le _ hp)).trans_eq h.standard.w.symm

theorem fee (depth : j ≤ M) (fee : r ≤ spent k j) :
    logK k^5 * r ≤ τ F := (h.large.spent_le depth fee).trans_eq h.global.tau.symm

theorem charge : logK k^5 * unitCost k ≤ τ F :=
  h.large.unit_le.trans_eq h.global.tau.symm

theorem start_cost : b.s + 1 ≤ unitCost k := by
  have lg : 2 ≤ logK k := by have := h.large.log_min; omega
  have left : b.s+1 ≤ logK k ^ 2 * b.s := by
    have le := Nat.mul_le_mul_right b.s
      (lg.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))
    have := h.fit.positive
    omega
  apply left.trans
  apply (Nat.le_div_iff_mul_le (show 0 < logK k^6 from Nat.pow_pos (Nat.succ_pos _))).mpr
  rw [mul_comm,← mul_assoc,← pow_add,h.standard.s]
  exact Nat.mul_div_le _ _

theorem initial_fee : b.f ≤ spent k 0 := by
  simpa only [spent,unitCost,mul_zero,zero_add,one_mul] using
    (h.standard.f.trans (log_power k (by decide : 6 ≤ 12)))

theorem enough : logK k * b.s ≤ k := by
  rw [h.standard.s]
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _)).trans
    (Nat.mul_div_le _ _)

end Regime
end LargeTransversals.Upper.Search

end
