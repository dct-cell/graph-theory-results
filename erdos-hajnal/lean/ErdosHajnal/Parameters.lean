module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Ring

/-!
# The parameters (Sections 3.2 and 4.1)

For a large integer `a` we put `d = 200 a^8`, `m = 2^(40 a^92)`, `q = (d^5)^(d^9)` and
`B = m^(1/(40a)) = 2^(a^91)`. This file contains the inequalities between these numbers. To compare
them we use that `d ≤ 2 ^ lam`, where `lam = O(log a)` is much smaller than `a`.
-/

@[expose] public section

namespace ErdosHajnal

/-- `d = 200 a^8`. -/
def dim (a : ℕ) : ℕ := 200 * a ^ 8

/-- `m = 2^(40 a^92)`. -/
def len (a : ℕ) : ℕ := 2 ^ (40 * a ^ 92)

/-- `B = 2^(a^91)`. -/
def B (a : ℕ) : ℕ := 2 ^ a ^ 91

/-- `q = (d^5)^(d^9)`. -/
def q (a : ℕ) : ℕ := (dim a ^ 5) ^ dim a ^ 9

/-- The integer `a` is sufficiently large. -/
def Large (a : ℕ) : Prop := 2 ^ 250 ≤ a

/-- An upper bound for the binary logarithm of `d`. -/
def lam (a : ℕ) : ℕ := 8 * Nat.log 2 a + 16

variable {a : ℕ}

theorem Large.le (ha : Large a) {n : ℕ} (hn : n ≤ 2 ^ 250 := by norm_num) : n ≤ a := hn.trans ha

theorem Large.pos (ha : Large a) : 0 < a := lt_of_lt_of_le (by positivity) ha

theorem Large.lam_le (ha : Large a) : 2 ^ 200 * lam a ≤ a := by
  have h1 : 250 ≤ Nat.log 2 a := (Nat.le_log_iff_pow_le (by norm_num) ha.pos.ne').2 ha
  refine le_trans ?_ (Nat.pow_log_le_self 2 ha.pos.ne')
  unfold lam
  generalize Nat.log 2 a = l at h1 ⊢
  obtain ⟨s, rfl⟩ : ∃ s, l = 250 + s := ⟨l - 250, by omega⟩
  have h2 : s < 2 ^ s := Nat.lt_two_pow_self
  rw [show 250 + s = 200 + (20 + (30 + s)) by omega, pow_add 2 200, pow_add 2 20]
  refine Nat.mul_le_mul_left _ ?_
  have : 2 ^ s ≤ 2 ^ (30 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  norm_num
  omega

/-- A constant times `lam a` is at most `a`. -/
theorem Large.mul_lam_le (ha : Large a) (C k : ℕ) (hC : C ≤ 2 ^ 200 := by norm_num) :
    C * lam a * a ^ k ≤ a ^ (k + 1) := by
  rw [pow_succ, Nat.mul_comm (a ^ k) a]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hC).trans ha.lam_le)

theorem lam_pos : 0 < lam a := by unfold lam; omega

theorem dim_le (a : ℕ) : dim a ≤ 2 ^ lam a := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a
  calc
    dim a ≤ 2 ^ 8 * (2 ^ (Nat.log 2 a).succ) ^ 8 :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h.le 8)
    _ = 2 ^ lam a := by rw [← pow_mul, ← pow_add]; unfold lam; congr 1; omega

theorem dim_pos (ha : 0 < a) : 0 < dim a := by unfold dim; positivity

theorem le_dim (a : ℕ) : 200 * a ≤ dim a :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) a)

theorem len_pos (a : ℕ) : 0 < len a := Nat.two_pow_pos _

theorem two_le_len (_ : 0 < a) : 2 ≤ len a := by
  refine Nat.le_self_pow ?_ 2
  positivity

theorem B_pos (a : ℕ) : 0 < B a := Nat.two_pow_pos _

theorem B_pow (a k : ℕ) : B a ^ (40 * a * k) = len a ^ k := by
  unfold B len
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

theorem q_le (a : ℕ) : q a ≤ 2 ^ (5 * 200 ^ 9 * lam a * a ^ 72) := by
  calc
    q a ≤ ((2 ^ lam a) ^ 5) ^ dim a ^ 9 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (dim_le a) 5) _
    _ = _ := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      unfold dim
      ring

theorem q_pos (ha : 0 < a) : 0 < q a := by
  have := dim_pos ha
  unfold q
  positivity

/-- `q^(3a+1) < m`. -/
theorem q_pow_lt (ha : Large a) : q a ^ (3 * a + 1) < len a := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (q_le a) _) ?_
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have h1 : 3 * a + 1 ≤ 4 * a := by have := ha.pos; omega
  calc
    _ ≤ 5 * 200 ^ 9 * lam a * a ^ 72 * (4 * a) := Nat.mul_le_mul_left _ h1
    _ = 4 * 5 * 200 ^ 9 * lam a * a ^ 73 := by ring
    _ ≤ a ^ 74 := ha.mul_lam_le _ _
    _ ≤ a ^ 92 := Nat.pow_le_pow_right ha.pos (by norm_num)
    _ < 40 * a ^ 92 := by have := Nat.pow_pos (n := 92) ha.pos; omega

/-- The number of classes in Step 2 of Construction 3.1 is less than `m`. -/
theorem classes_le (ha : Large a) :
    (4 * dim a ^ 19 + 1) ^ ((3 * a + 1) * dim a ^ 9 * dim a ^ 2) ≤ len a := by
  have h1 : 4 * dim a ^ 19 + 1 ≤ 2 ^ (22 * lam a) := by
    have h2 : dim a ^ 19 ≤ 2 ^ (19 * lam a) := by
      rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (dim_le a) 19
    have h3 : 1 ≤ 2 ^ (19 * lam a) := Nat.one_le_two_pow
    have h4 : 2 ^ 3 * 2 ^ (19 * lam a) ≤ 2 ^ (22 * lam a) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by have := lam_pos (a := a); omega)
    omega
  refine (Nat.pow_le_pow_left h1 _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h2 : 3 * a + 1 ≤ 4 * a := by have := ha.pos; omega
  calc
    _ ≤ 22 * lam a * (4 * a * dim a ^ 9 * dim a ^ 2) := by gcongr
    _ = 22 * 4 * 200 ^ 11 * lam a * a ^ 89 := by unfold dim; ring
    _ ≤ a ^ 90 := ha.mul_lam_le _ _
    _ ≤ a ^ 92 := Nat.pow_le_pow_right ha.pos (by norm_num)
    _ ≤ 40 * a ^ 92 := by omega

/-- The inequality (4.3). -/
theorem images_lt (ha : Large a) :
    q a ^ (dim a * ((3 * a + 1) * (3 * a + 9).choose 9) + 1) < B a := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (q_le a) _) ?_
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have h1 : 3 * a + 1 ≤ 4 * a := by have := ha.pos; omega
  have h2 : (3 * a + 9).choose 9 ≤ (12 * a) ^ 9 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by have := ha.pos; omega) 9)
  have h3 : 1 ≤ a ^ 18 := Nat.one_le_pow _ _ ha.pos
  calc
    _ ≤ 5 * 200 ^ 9 * lam a * a ^ 72 * (dim a * (4 * a * (12 * a) ^ 9) + a ^ 18) := by gcongr
    _ = 5 * 200 ^ 9 * (800 * 12 ^ 9 + 1) * lam a * a ^ 90 := by unfold dim; ring
    _ < (5 * 200 ^ 9 * (800 * 12 ^ 9 + 1) + 1) * lam a * a ^ 90 := by
      have := Nat.mul_pos (lam_pos (a := a)) (Nat.pow_pos (n := 90) ha.pos)
      rw [Nat.mul_assoc, Nat.mul_assoc _ (lam a)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) this
    _ ≤ a ^ 91 := ha.mul_lam_le _ _

/-- `2^(20 a^92)` is the square root of `m`. -/
theorem sqrt_len (a : ℕ) : (2 ^ (20 * a ^ 92)) ^ 2 = len a := by
  unfold len; rw [← pow_mul]; congr 1; ring

/-- The number of vertices lost in the proof of Proposition 4.1 is small. -/
theorem loss_le (ha : Large a) : 8 * dim a ^ 9 * B a * 2 ^ (20 * a ^ 92) ≤ len a ^ 2 := by
  have h1 : 8 * dim a ^ 9 ≤ 2 ^ (12 * lam a) := by
    calc
      8 * dim a ^ 9 ≤ 2 ^ 3 * (2 ^ lam a) ^ 9 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (dim_le a) 9)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by have := lam_pos (a := a); omega)
  calc
    _ ≤ 2 ^ (12 * lam a) * 2 ^ a ^ 91 * 2 ^ (20 * a ^ 92) := by unfold B; gcongr
    _ = 2 ^ (12 * lam a + a ^ 91 + 20 * a ^ 92) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (40 * a ^ 92 * 2) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h2 := ha.mul_lam_le 12 0
      rw [pow_zero, mul_one, zero_add, pow_one] at h2
      have h3 : a ≤ a ^ 92 := Nat.le_self_pow (by norm_num) a
      have h4 : a ^ 91 ≤ a ^ 92 := Nat.pow_le_pow_right ha.pos (by norm_num)
      omega
    _ = len a ^ 2 := by unfold len; rw [← pow_mul]

/-- A lower bound for the expectation of `|F|` in the proof of Lemma 4.3. -/
theorem expected_le (ha : Large a) {i : ℕ} (hi : i ≤ 3 * a) :
    2 * (i + 9).choose 9 * (1000 * a ^ 44) ≤ (a ^ 6).choose 9 := by
  have h1 : (i + 9).choose 9 ≤ (12 * a) ^ 9 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by have := ha.pos; omega) 9)
  have h2 : (a ^ 6) ^ 9 ≤ 2 ^ 9 * (Nat.factorial 9 * (a ^ 6).choose 9) := by
    have h3 : a ^ 6 ≤ 2 * (a ^ 6 + 1 - 9) := by
      have h4 : a ≤ a ^ 6 := Nat.le_self_pow (by norm_num) a
      have := ha.le (n := 100)
      omega
    refine (Nat.pow_le_pow_left h3 9).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial (a ^ 6) 9).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose _ _))
  have h5 : Nat.factorial 9 = 362880 := by decide
  rw [h5] at h2
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ 9 * 362880) ?_ (by norm_num)
  calc
    _ ≤ 2 ^ 9 * 362880 * (2 * (12 * a) ^ 9 * (1000 * a ^ 44)) := by gcongr
    _ = 2 ^ 9 * 362880 * 2 * 12 ^ 9 * 1000 * a ^ 53 := by ring
    _ ≤ a * a ^ 53 := Nat.mul_le_mul_right _ ha.le
    _ = (a ^ 6) ^ 9 := by ring
    _ ≤ _ := by rw [Nat.mul_assoc]; exact h2

/-- There is an integer `k` with `k ≤ q^(1-1/(2d)) < k + 1`. -/
theorem exists_root (a : ℕ) (hd : 0 < dim a) :
    ∃ k, k ^ (2 * dim a) ≤ q a ^ (2 * dim a - 1) ∧
      q a ^ (2 * dim a - 1) < (k + 1) ^ (2 * dim a) := by
  have h : ∃ l, q a ^ (2 * dim a - 1) < l ^ (2 * dim a) := by
    refine ⟨q a ^ (2 * dim a - 1) + 1, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by omega) _)
  have h0 : Nat.find h ≠ 0 := fun h0 => by
    have := Nat.find_spec h
    rw [h0, zero_pow (by omega)] at this
    exact absurd this (Nat.not_lt_zero _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hspec := Nat.find_spec h
  rw [hk] at hspec
  exact ⟨k, not_lt.1 (Nat.find_min h (by omega)), hspec⟩

/-- The union bound in the proof of Lemma 4.3. There are `g ≤ 2^(3d)` choices of `I, A, j` and
at most `i ≤ d^9` sets in `F`, the tuple (4.2) without one entry takes at most `n ≤ B / q` values,
and each of the `B` vertices is assigned `j` for `a^36` sets. -/
theorem union_lt (ha : Large a) {g i n k : ℕ} (hg : g ≤ 2 ^ (3 * dim a)) (hi : i ≤ dim a ^ 9)
    (hn : n * q a ≤ B a) (hk : k ^ (2 * dim a) ≤ q a ^ (2 * dim a - 1)) :
    g * (((2 ^ q a) ^ n) ^ i * ((len a ^ dim a) ^ B a * (2 ^ i) ^ B a)) * k ^ (B a * a ^ 36) <
      q a ^ (B a * a ^ 36) := by
  have hd := dim_pos ha.pos
  have hq := q_pos ha.pos
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * dim a +
      (B a * dim a ^ 9 + (40 * a ^ 92 * dim a * B a + dim a ^ 9 * B a)) := ⟨_, rfl⟩
  have h1 : g * (((2 ^ q a) ^ n) ^ i * ((len a ^ dim a) ^ B a * (2 ^ i) ^ B a)) ≤ 2 ^ E := by
    rw [hE, pow_add, pow_add, pow_add]
    refine Nat.mul_le_mul hg (Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_))
    · rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [← Nat.mul_assoc, Nat.mul_comm (q a)]
      exact Nat.mul_le_mul hn hi
    · unfold len; rw [← pow_mul, ← pow_mul]
      exact (congrArg _ (Nat.mul_assoc _ _ _).symm).le
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hi)
  -- the main estimate, where the exponents are of order `B a^108`
  have h2 : 2 * dim a * E < 5 * dim a ^ 9 * (B a * a ^ 36) := by
    have hB := B_pos a
    have ha1 : 0 < a := ha.pos
    have e1 : dim a ≤ a ^ 100 * B a := by
      calc
        dim a ≤ a * a ^ 8 := Nat.mul_le_mul_right _ ha.le
        _ = a ^ 9 := by ring
        _ ≤ a ^ 100 := Nat.pow_le_pow_right ha1 (by norm_num)
        _ ≤ _ := Nat.le_mul_of_pos_right _ hB
    have e2 : dim a ^ 9 ≤ a ^ 100 := by
      calc
        dim a ^ 9 = 200 ^ 9 * a ^ 72 := by unfold dim; ring
        _ ≤ a * a ^ 72 := Nat.mul_le_mul_right _ ha.le
        _ = a ^ 73 := by ring
        _ ≤ _ := Nat.pow_le_pow_right ha1 (by norm_num)
    have e3 : E ≤ 8005 * a ^ 100 * B a := by
      calc
        E ≤ 3 * (a ^ 100 * B a) +
            (B a * a ^ 100 + (40 * a ^ 92 * dim a * B a + a ^ 100 * B a)) := by
          rw [hE]; gcongr
        _ = _ := by unfold dim; ring
    calc
      _ ≤ 2 * dim a * (8005 * a ^ 100 * B a) := Nat.mul_le_mul_left _ e3
      _ = 2 * 200 * 8005 * (a ^ 108 * B a) := by unfold dim; ring
      _ < 5 * 200 ^ 9 * (a ^ 108 * B a) :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos (Nat.pow_pos ha1) hB)
      _ = _ := by unfold dim; ring
  have h3 : 2 ^ (5 * dim a ^ 9) ≤ q a := by
    unfold q
    rw [pow_mul]
    refine Nat.pow_le_pow_left (Nat.pow_le_pow_left ?_ 5) _
    have := le_dim a
    have := ha.pos
    omega
  refine lt_of_pow_lt_pow_left₀ (2 * dim a) (Nat.zero_le _) ?_
  obtain ⟨P, hP⟩ : ∃ P, P = B a * a ^ 36 := ⟨_, rfl⟩
  rw [← hP] at h2 ⊢
  calc
    _ ≤ (2 ^ E * k ^ P) ^ (2 * dim a) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h1) _
    _ = 2 ^ (2 * dim a * E) * (k ^ (2 * dim a)) ^ P := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm E, Nat.mul_comm P]
    _ ≤ 2 ^ (2 * dim a * E) * (q a ^ (2 * dim a - 1)) ^ P :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk P)
    _ < q a ^ P * (q a ^ (2 * dim a - 1)) ^ P := by
      refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (Nat.pow_pos hq))
      refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) h2) ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left h3 P
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      obtain ⟨e, he⟩ : ∃ e, 2 * dim a = e + 1 := ⟨2 * dim a - 1, by omega⟩
      rw [he, Nat.add_sub_cancel]
      ring

/-- `B^3 ≤ m`. -/
theorem B_cube_le (ha : 0 < a) : B a ^ 2 * B a ≤ len a := by
  calc
    B a ^ 2 * B a = B a ^ 3 := (pow_succ _ _).symm
    _ ≤ B a ^ (40 * a * 1) := Nat.pow_le_pow_right (B_pos a) (by omega)
    _ = len a := by rw [B_pow, pow_one]

/-- Few vertices have an exceptional value. Here `t = 100 a^2` and `r ≤ d`. -/
theorem exceptional_le (ha : Large a) {r : ℕ} (hr : r ≤ dim a) :
    4 * (100 * a ^ 2) * r * B a ^ 2 * B a ≤ B a ^ 4 := by
  have h1 : 4 * (100 * a ^ 2) * dim a ≤ B a := by
    calc
      _ = 80000 * a ^ 10 := by unfold dim; ring
      _ ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha.le
      _ = a ^ 11 := by ring
      _ ≤ (2 ^ a) ^ 11 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 11
      _ ≤ B a := by
        unfold B
        rw [← pow_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        rw [show a ^ 91 = a * a ^ 90 by ring]
        exact Nat.mul_le_mul_left _ (ha.le.trans (Nat.le_self_pow (by norm_num) a))
  calc
    _ ≤ 4 * (100 * a ^ 2) * dim a * B a ^ 2 * B a := by gcongr
    _ ≤ B a * B a ^ 2 * B a := by gcongr
    _ = _ := by ring

/-- The final contradiction in Section 4.4: `d^t m^(d-5a/2)` is smaller than
`m^(d-2a-1/2) / 4`. -/
theorem final_lt (ha : Large a) {r w w₀ : ℕ} (hr : r ≤ dim a)
    (hw : len a ^ (dim a - 2 * a) ≤ w) (hw₀ : w ^ 2 ≤ len a * w₀ ^ 2) :
    (4 * r ^ (100 * a ^ 2)) ^ 2 * len a ^ (2 * r) < (B a ^ 2) ^ (100 * a ^ 2) * w₀ ^ 2 := by
  have ha0 := ha.pos
  have hd := le_dim a
  have hB : (B a ^ 2) ^ (100 * a ^ 2) = len a ^ (5 * a) := by
    rw [← pow_mul, ← B_pow]; congr 1; ring
  -- `16 d^(2t) < m^(a-1)`
  have h1 : (4 * dim a ^ (100 * a ^ 2)) ^ 2 < len a ^ (a - 1) := by
    calc
      _ ≤ (2 ^ 2 * (2 ^ lam a) ^ (100 * a ^ 2)) ^ 2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (dim_le a) _)) 2
      _ = 2 ^ (4 + 200 * lam a * a ^ 2) := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      _ < 2 ^ (40 * a ^ 92 * (a - 1)) := by
        refine Nat.pow_lt_pow_right (by norm_num) ?_
        have h2 : 200 * lam a * a ^ 2 ≤ a ^ 3 := ha.mul_lam_le 200 2
        have h3 : a ^ 3 ≤ a ^ 92 := Nat.pow_le_pow_right ha0 (by norm_num)
        have h4 : a ^ 92 * 1 ≤ a ^ 92 * (a - 1) :=
          Nat.mul_le_mul_left _ (by have := ha.le (n := 2); omega)
        have h5 : 4 ≤ a ^ 92 := ha.le.trans (Nat.le_self_pow (by norm_num) a)
        rw [Nat.mul_assoc 40]
        omega
      _ = _ := by unfold len; exact pow_mul _ _ _
  have hm := len_pos a
  refine Nat.lt_of_mul_lt_mul_left (a := len a) ?_
  calc
    _ ≤ len a * ((4 * dim a ^ (100 * a ^ 2)) ^ 2 * len a ^ (2 * dim a)) := by
      gcongr
    _ < len a * (len a ^ (a - 1) * len a ^ (2 * dim a)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hm)) hm
    _ = len a ^ (5 * a) * (len a ^ (dim a - 2 * a)) ^ 2 := by
      rw [← pow_add, ← pow_succ', ← pow_mul, ← pow_add]
      exact congrArg _ (by omega)
    _ ≤ len a ^ (5 * a) * (len a * w₀ ^ 2) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hw 2).trans hw₀)
    _ = _ := by rw [hB]; ring

end ErdosHajnal
