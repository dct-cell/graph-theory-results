module

public import LongHoles.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The growth of the parameters

The number `m a` grows so slowly that `m (a + 1) ^ 24` is smaller than
`exp ((log n) ^ (1 - 1 / 100))` for all `n ≥ m a ^ a`, if `a` is large.
-/

@[expose] public section

namespace LongHoles.Nine.Num

variable {a : ℕ}

theorem d_succ (h : 1 ≤ a) : d (a + 1) ≤ 2 ^ 6 * d a := by
  unfold d
  calc
    200 * (a + 1) ^ 6 ≤ 200 * (2 * a) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2 ^ 6 * (200 * a ^ 6) := by ring

theorem L_succ (h : 1 ≤ a) : L (a + 1) + 1 ≤ 2 ^ 16 * (L a + 1) := by
  have h1 : L (a + 1) ≤ 2 ^ 16 * L a := by
    unfold L ρ
    calc
      s (a + 1) ^ 9 * ((s (a + 1) + 1) * d (a + 1)) ≤
          (2 * s a) ^ 9 * ((2 * (s a + 1)) * (2 ^ 6 * d a)) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.mul_le_mul ?_ (d_succ h))
        · unfold s; omega
        · unfold s; omega
      _ = 2 ^ 16 * (s a ^ 9 * ((s a + 1) * d a)) := by ring
  omega

theorem μ_succ (h : 1 ≤ a) : μ (a + 1) ≤ 2 ^ 17 * μ a := by
  unfold μ
  calc
    40 * (a + 1) * (L (a + 1) + 1) ≤ 40 * (2 * a) * (2 ^ 16 * (L a + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (L_succ h)
    _ = 2 ^ 17 * (40 * a * (L a + 1)) := by ring

theorem p_succ (h : 1 ≤ a) : p (a + 1) ≤ 2 ^ 54 * p a := by
  unfold p
  calc
    d (a + 1) ^ 9 ≤ (2 ^ 6 * d a) ^ 9 := Nat.pow_le_pow_left (d_succ h) _
    _ = 2 ^ 54 * d a ^ 9 := by ring

/-- The exponent of `m a` as a power of `3 * d a`. -/
def expo (a : ℕ) : ℕ := 2 * d a * p a * μ a

theorem m_eq (a : ℕ) : m a = (3 * d a) ^ expo a := by
  unfold m q r expo
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  congr 1
  ring

theorem expo_succ (h : 1 ≤ a) : expo (a + 1) ≤ 2 ^ 77 * expo a := by
  unfold expo
  calc
    2 * d (a + 1) * p (a + 1) * μ (a + 1) ≤
        2 * (2 ^ 6 * d a) * (2 ^ 54 * p a) * (2 ^ 17 * μ a) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (d_succ h)) (p_succ h)) (μ_succ h)
    _ = 2 ^ 77 * (2 * d a * p a * μ a) := by ring

/-- Consecutive values of `m` are polynomially related. -/
theorem exists_exponent : ∃ C : ℕ, ∀ a, 1 ≤ a → m (a + 1) ≤ m a ^ C := by
  refine ⟨2 * 2 ^ 77, fun a h => ?_⟩
  generalize hN : 2 ^ 77 = N
  have he := expo_succ h
  rw [hN] at he
  have hd : 200 ≤ d a := Nat.le_mul_of_pos_right _ (Nat.pow_pos h)
  have hbase : 3 * d (a + 1) ≤ (3 * d a) ^ 2 := by
    calc
      3 * d (a + 1) ≤ 3 * (2 ^ 6 * d a) := Nat.mul_le_mul_left _ (d_succ h)
      _ = 64 * (3 * d a) := by ring
      _ ≤ 3 * d a * (3 * d a) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (sq _).symm
  have hpos : 0 < d (a + 1) := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos _))
  rw [m_eq, m_eq]
  calc
    (3 * d (a + 1)) ^ expo (a + 1) ≤ (3 * d (a + 1)) ^ (N * expo a) :=
      Nat.pow_le_pow_right (by omega) he
    _ ≤ ((3 * d a) ^ 2) ^ (N * expo a) := Nat.pow_le_pow_left hbase _
    _ = ((3 * d a) ^ expo a) ^ (2 * N) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      ring

theorem expo_le (ha : 10 ^ 27 ≤ a) : expo a * (3 * d a) ≤ a ^ 85 := by
  calc
    expo a * (3 * d a) = 240 * a * d a ^ 11 * (L a + 1) := by unfold expo p μ; ring
    _ ≤ 240 * a * d a ^ 11 * (2 * ((4 * a) ^ 10 * d a)) := Nat.mul_le_mul_left _ (L_le ha)
    _ = (240 * 2 * 4 ^ 10 * 200 ^ 12) * a ^ 83 := by unfold d; ring
    _ ≤ a ^ 2 * a ^ 83 := by
      refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.pow_le_pow_left ha 2))
      norm_num
    _ = a ^ 85 := by ring

theorem log_m_le (ha : 10 ^ 27 ≤ a) : Real.log (m a) ≤ (a : ℝ) ^ 85 := by
  have hd : (0 : ℝ) < 3 * d a := by exact_mod_cast Nat.mul_pos (by norm_num) (d_pos ha)
  have h1 : Real.log (3 * d a) ≤ 3 * d a := by
    have := Real.log_le_sub_one_of_pos hd
    linarith
  rw [m_eq, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (expo a : ℝ) * Real.log (3 * d a) ≤ expo a * (3 * d a) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((expo a * (3 * d a) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((a ^ 85 : ℕ) : ℝ) := Nat.cast_le.mpr (expo_le ha)
    _ = (a : ℝ) ^ 85 := by push_cast; ring

/-- If `a` is large and `n ≥ m a ^ a`, then `m (a + 1) ^ 24 < exp ((log n) ^ (1 - 1 / 100))`. -/
theorem bound {C n : ℕ} (hC : ∀ a, 1 ≤ a → m (a + 1) ≤ m a ^ C) (ha : 10 ^ 27 ≤ a)
    (hlarge : (24 * C) ^ 100 < a) (hn : m a ^ a ≤ n) :
    ((m (a + 1) : ℝ)) ^ 24 < Real.exp (Real.log n ^ (1 - 1 / 100 : ℝ)) := by
  have hm : 1 < m a := m_gt ha
  have hmR : (1 : ℝ) < m a := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m a := by linarith
  have ha0 : 0 < a := a_pos ha
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  set l := Real.log (m a) with hl
  have hl0 : 0 < l := Real.log_pos hmR
  have hl1 : l ≤ (a : ℝ) ^ 85 := log_m_le ha
  have h1 : (a : ℝ) * l ≤ Real.log n := by
    rw [hl, ← Real.log_pow]
    refine Real.log_le_log (pow_pos hm0 _) ?_
    exact_mod_cast hn
  have h2 : ((m (a + 1) : ℝ)) ^ 24 ≤ Real.exp (24 * C * l) := by
    have h3 : ((m (a + 1) : ℝ)) ≤ (m a : ℝ) ^ C := by exact_mod_cast hC a ha0
    calc
      ((m (a + 1) : ℝ)) ^ 24 ≤ ((m a : ℝ) ^ C) ^ 24 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
      _ = Real.exp l ^ (C * 24) := by rw [hl, Real.exp_log hm0, pow_mul]
      _ = Real.exp (24 * C * l) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have h4 : 24 * (C : ℝ) * l < ((a : ℝ) * l) ^ (1 - 1 / 100 : ℝ) := by
    have hal : 0 ≤ (a : ℝ) * l := by positivity
    refine lt_of_pow_lt_pow_left₀ 100 (Real.rpow_nonneg hal _) ?_
    have e : (((a : ℝ) * l) ^ (1 - 1 / 100 : ℝ)) ^ 100 = ((a : ℝ) * l) ^ 99 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hal, ← Real.rpow_natCast]
      norm_num
    rw [e]
    have hCR : (24 * (C : ℝ)) ^ 100 < a := by exact_mod_cast hlarge
    calc
      (24 * (C : ℝ) * l) ^ 100 = (24 * (C : ℝ)) ^ 100 * l * l ^ 99 := by ring
      _ ≤ (24 * (C : ℝ)) ^ 100 * (a : ℝ) ^ 85 * l ^ 99 := by gcongr
      _ < a * (a : ℝ) ^ 85 * l ^ 99 := by gcongr
      _ = (a : ℝ) ^ 86 * l ^ 99 := by ring
      _ ≤ (a : ℝ) ^ 99 * l ^ 99 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ haR (by norm_num)) (by positivity)
      _ = ((a : ℝ) * l) ^ 99 := by ring
  refine h2.trans_lt (Real.exp_lt_exp.mpr (h4.trans_le ?_))
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

/-- Every large integer lies between two consecutive numbers `m a ^ a`. -/
theorem exists_between {b n : ℕ} (hb : 10 ^ 27 ≤ b) (hn : m b ^ b ≤ n) :
    ∃ a ≥ b, m a ^ a ≤ n ∧ n ≤ m (a + 1) ^ (a + 1) := by
  have hex : ∃ j, n < m (b + j) ^ (b + j) := by
    refine ⟨n, ?_⟩
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (b + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (m_gt (by omega)) _
  classical
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact absurd hn (not_le.mpr this)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 := Nat.find_spec hex
  rw [hj] at h1
  exact ⟨b + j, Nat.le_add_right _ _, not_lt.mp (Nat.find_min hex (by omega)), h1.le⟩

end LongHoles.Nine.Num
