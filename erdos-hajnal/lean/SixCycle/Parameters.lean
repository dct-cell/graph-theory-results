module

public import SixCycle.Blocks
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parameters

For a given `ε > 0` we choose the parameters in the following order. Let `H` be an integer with
`H ≥ 200` and `ε * H ≥ 7`, and let

`R = 5 * H`, `h = 100 ^ (R + 1)`, `a = H * h`, `s = R * h`.

Then let `k` be a sufficiently large integer, and let

`d = k ^ 3`, `D = d ^ (20 ^ R)`, `B = D / d`, `c = d ^ 2`.

There are `D` positions, which form `d` rows of `B` positions, and the blocks have the levels
`0, …, R`. The number of rows on which two adjacent words agree is one of `h, 2 * h, …, R * h = s`.
The size `N` of the alphabet is chosen at the end. If `m = N ^ B` is the number of possible
restrictions of a word to a row, then the graph for the main theorem has up to `m ^ a` vertices.

The structure `Params ε` contains these numbers and the inequalities between them that are used in
the proof. The theorem `exists_params` shows that they exist.
-/

@[expose] public section

namespace SixCycle

/-- The parameters for a given `ε`, with the inequalities that are used in the proof. -/
structure Params (ε : ℝ) where
  /-- An integer that is large in terms of `1 / ε`. -/
  H : ℕ
  /-- The last level: the blocks of level `R` are single positions. -/
  R : ℕ
  /-- The number of rows on which two adjacent words agree is a multiple of `h`. -/
  h : ℕ
  /-- The graph for the main theorem has at most `m ^ a` vertices, where `m` is the number of
  possible restrictions of a word to a row. -/
  a : ℕ
  /-- Two adjacent words agree on at most `s` rows. -/
  s : ℕ
  /-- The number of rows chosen for the first family of closed sets. -/
  k : ℕ
  /-- The number of rows. -/
  d : ℕ
  /-- The number of positions. -/
  D : ℕ
  /-- The number of positions in a row. -/
  B : ℕ
  /-- Half of the number of spare blocks in a block. -/
  c : ℕ
  R_eq : R = 5 * H
  h_eq : h = 100 ^ (R + 1)
  a_eq : a = H * h
  s_eq : s = R * h
  d_eq : d = k ^ 3
  D_eq : D = numBlocks d R
  B_eq : B = blockSize d R 0
  H_ge : 200 ≤ H
  h_pos : 0 < h
  a_pos : 0 < a
  d_ge : 100 ≤ d
  a_small : 4 * a + 1 < d
  s_small : s < d
  h_small : 4 * h ≤ k
  k_big : 2000 * (a + 1) ^ 2 ≤ k
  /-- The number `m ^ (3 * h + 2)`, which bounds the size of the cliques, is less than
  `(m ^ a) ^ (ε / 2)`. -/
  exponent : 3 * (h : ℝ) + 2 < ε * a / 2
  /-- There are more than `M * (D + 1) * D ^ 2` ways to choose `h` of `k` rows, where
  `M = 4000 * D ^ 6`. -/
  hit_count : 4000 * D ^ 6 * (D + 1) * D ^ 2 < k.choose h
  /-- For a set `P` of at most `s` rows there are fewer than `D ^ 2 / 8` values `f_{P',u}(x)` with
  `P' ⊆ P`, because there are at most `2 ^ s` sets `P'` and at most `D + 1` sets `u` for each. -/
  uniform_width : (D + 1) * 2 ^ s + 1 ≤ D ^ 2 / 8
  c_le : c ≤ D
  /-- The condition for the existence of `2 * c` spare blocks in a block. -/
  c_small : 16 * c ≤ d ^ 5
  /-- The condition for the choice of the maps `π_u`, which read off a set of rows. The number of
  sets of rows is at most `2 ^ d`. -/
  decoder : 12 * (D + 1) ^ 3 * (2 ^ d + 1) < 2 ^ c

namespace Params

variable {ε : ℝ} (p : Params ε)

/-- The size of the alphabet is `q ^ μ`, where `q` is the number of possible values of the maps
`f_{P,u}`. -/
def μ : ℕ := p.D ^ 4

/-- The number of sets of rows in the property of the random maps: if for `M` sets `P` of the same
size the value `f_{P,u}(x)` lies in a short list that is determined by the other values, then there
are only few possibilities for `x` on `u`. -/
def M : ℕ := 4000 * p.D ^ 6

/-- The size of the alphabet, if the maps `f_{P,u}` have `q` possible values. -/
def N (q : ℕ) : ℕ := q ^ p.μ

theorem R_pos : 0 < p.R := by have := p.H_ge; rw [p.R_eq]; omega

theorem d_pos : 0 < p.d := by have := p.d_ge; omega

theorem B_pos : 0 < p.B := by
  rw [p.B_eq]
  exact Nat.pow_pos p.d_pos

theorem D_pos : 0 < p.D := by
  rw [p.D_eq]
  exact Nat.pow_pos p.d_pos

theorem k_sq_le_B : p.k ^ 2 ≤ p.B := by
  have h : 20 ≤ 20 ^ p.R := Nat.le_self_pow p.R_pos.ne' 20
  have hk : 0 < p.k := by have := p.h_small; have := p.h_pos; omega
  calc
    p.k ^ 2 ≤ p.k ^ 3 := Nat.pow_le_pow_right hk (by decide)
    _ = p.d := p.d_eq.symm
    _ ≤ p.d ^ (20 ^ p.R - 20 ^ 0) := Nat.le_self_pow (by omega) _
    _ = p.B := p.B_eq.symm

/-- The positions form `d` rows of `B` positions. -/
theorem D_mul : p.D = p.d * p.B := by
  rw [p.D_eq, p.B_eq, numBlocks, blockSize, Nat.pow_zero, Nat.mul_comm, ← Nat.pow_succ]
  exact congrArg _ (Nat.sub_add_cancel (Nat.pow_pos (by decide))).symm

theorem h_le_a : p.h ≤ p.a := by
  rw [p.a_eq]
  exact Nat.le_mul_of_pos_left _ (by have := p.H_ge; omega)

theorem h_le_s : p.h ≤ p.s := by
  rw [p.s_eq]
  exact Nat.le_mul_of_pos_left _ p.R_pos

theorem a_large : 100 * p.h ≤ p.a := by
  rw [p.a_eq]
  exact Nat.mul_le_mul_right _ (by have := p.H_ge; omega)

theorem s_large : 5 * p.a = p.s := by rw [p.s_eq, p.a_eq, p.R_eq, Nat.mul_assoc]

/-- The inequalities between the exponents that are used for the random subset. -/
theorem enough_for_sampling : 3 * p.h + 5 < p.a ∧ 4 * p.a < p.d := by
  have := p.h_pos
  have := p.a_large
  have := p.a_small
  omega

/-- The condition for the choice of the maps `π_u`, if there are `L ≤ 2 ^ d` sets of rows. -/
theorem decoder_of_le {L : ℕ} (hl : L ≤ 2 ^ p.d) :
    12 * (p.D + 1) ^ 3 * (L + 1) < 2 ^ p.c :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)) p.decoder

/-- The condition for the existence of `2 * c` spare blocks in the blocks of a level with `n`
blocks. -/
theorem enough_spare_blocks {n : ℕ} (hn : p.d ≤ n) : 8 * (2 * p.c) ≤ n ^ 5 := by
  rw [← Nat.mul_assoc]
  exact p.c_small.trans (Nat.pow_le_pow_left hn _)

theorem hit_count_of_le {j : ℕ} (hj : p.h ≤ j) (hj' : j ≤ 2 * p.h) :
    p.M * (p.D + 1) * p.D ^ 2 < p.k.choose j := by
  have hsmall := p.h_small
  refine p.hit_count.trans_le ?_
  induction hj with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Suppose that `i ≤ 3 * a` rows are given. Then we can add `j` further rows with `h ≤ j < 2 * h`
such that the total number of rows is `t * h` with `1 ≤ t ≤ R`. There are more than
`M * (D + 1) * D ^ 2` ways to choose `j` of `k` rows. -/
theorem exists_level {i : ℕ} (hi : i ≤ 3 * p.a) :
    ∃ t j : ℕ, 1 ≤ t ∧ t ≤ p.R ∧ p.h ≤ j ∧ j < 2 * p.h ∧ i + j = t * p.h ∧
      p.M * (p.D + 1) * p.D ^ 2 < p.k.choose j := by
  have hh := p.h_pos
  have hd := Nat.div_add_mod' i p.h
  have hr := Nat.mod_lt i hh
  obtain ⟨t, j, ht, hj, hj', he⟩ :
      ∃ t j : ℕ, 1 ≤ t ∧ p.h ≤ j ∧ j < 2 * p.h ∧ i + j = t * p.h := by
    by_cases h0 : i % p.h = 0
    · refine ⟨i / p.h + 1, p.h, Nat.succ_pos _, le_rfl, by omega, ?_⟩
      rw [Nat.add_mul]
      omega
    · refine ⟨i / p.h + 2, 2 * p.h - i % p.h, Nat.succ_pos _, by omega, by omega, ?_⟩
      rw [Nat.add_mul]
      omega
  refine ⟨t, j, ht, Nat.le_of_mul_le_mul_right ?_ hh, hj, hj', he, p.hit_count_of_le hj hj'.le⟩
  rw [← he, ← p.s_eq, ← p.s_large]
  have := p.h_le_a
  omega

end Params

/-! ### Existence -/

/-- The inequality `hit_count`. Let `D = k ^ (3 * e)`, where `27 * e < h` and `k` is large in terms
of `h`. The number of ways to choose `h` of `k` rows is at least `(k / 2) ^ h / h!`, so it is larger
than `8000 * D ^ 9`. -/
theorem hit_count_of_large {k h e D : ℕ} (hh : 4 * h ≤ k) (hk : 8000 * (2 ^ h * h.factorial) < k)
    (he : 27 * e + 1 ≤ h) (hD : D = (k ^ 3) ^ e) :
    4000 * D ^ 6 * (D + 1) * D ^ 2 < k.choose h := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hD0 : 0 < D := hD ▸ Nat.pow_pos (Nat.pow_pos hk0)
  have hfac := Nat.pow_sub_le_descFactorial k h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hfac
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ h * h.factorial) ?_
  calc
    _ ≤ 2 ^ h * h.factorial * (4000 * D ^ 6 * (2 * D) * D ^ 2) := by gcongr; omega
    _ = 8000 * (2 ^ h * h.factorial) * k ^ (27 * e) := by rw [hD]; ring
    _ < k * k ^ (27 * e) := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos hk0)
    _ = k ^ (27 * e + 1) := (Nat.pow_succ').symm
    _ ≤ k ^ h := Nat.pow_le_pow_right hk0 he
    _ ≤ (2 * (k + 1 - h)) ^ h := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ h * (k + 1 - h) ^ h := Nat.mul_pow _ _ _
    _ ≤ 2 ^ h * (h.factorial * k.choose h) := Nat.mul_le_mul_left _ hfac
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- The inequality `uniform_width`, if `D` is large in terms of `s`. -/
theorem uniform_width_of_large {D s : ℕ} (hD : 32 * 2 ^ s ≤ D) :
    (D + 1) * 2 ^ s + 1 ≤ D ^ 2 / 8 := by
  have h : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [Nat.le_div_iff_mul_le (by decide)]
  nlinarith [Nat.mul_le_mul_left D hD]

/-- The inequality `decoder` for `c = d ^ 2` and `D = d ^ e`, if `d` is large in terms of `e`. -/
theorem decoder_of_large {d e D : ℕ} (hd : 100 ≤ d) (he : 3 * e + 20 ≤ d) (hD : D = d ^ e) :
    12 * (D + 1) ^ 3 * (2 ^ d + 1) < 2 ^ (d ^ 2) := by
  have h1 : D + 1 ≤ 2 ^ (d * e + 1) := by
    have h : D ≤ 2 ^ (d * e) := by
      rw [hD, Nat.pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have : 1 ≤ 2 ^ (d * e) := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  have h2 : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  calc
    _ ≤ 2 ^ 4 * (2 ^ (d * e + 1)) ^ 3 * 2 ^ (d + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h1 _)) h2
    _ = 2 ^ (4 + (d * e + 1) * 3 + (d + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left d he])

/-- The parameters exist for every `ε > 0`. -/
theorem exists_params {ε : ℝ} (hε : 0 < ε) : Nonempty (Params ε) := by
  obtain ⟨H, hH, hεH⟩ : ∃ H : ℕ, 200 ≤ H ∧ 7 ≤ ε * H := by
    obtain ⟨H, hH⟩ := exists_nat_ge (7 / ε)
    refine ⟨max H 200, le_max_right _ _, (div_le_iff₀' hε).1 (hH.trans ?_)⟩
    exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨R, hR⟩ : ∃ R, R = 5 * H := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 100 ^ (R + 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = H * h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = R * h := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 20 ^ R := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 101 + 4 * a + s + 4 * h + 2000 * (a + 1) ^ 2 +
    8000 * (2 ^ h * h.factorial) + 3 * e + 32 * 2 ^ s := ⟨_, rfl⟩
  have hh5 : 5 ≤ h := hh ▸ (show 5 ≤ 100 by decide).trans (Nat.le_self_pow (Nat.succ_ne_zero R) _)
  have he20 : 20 ≤ e := he ▸ Nat.le_self_pow (by omega) _
  have heh : 27 * e + 1 ≤ h := by
    have h1 : 20 ^ R ≤ 100 ^ R := Nat.pow_le_pow_left (by decide) R
    rw [Nat.pow_succ] at hh
    omega
  have hkd : k ≤ k ^ 3 := Nat.le_self_pow (by decide) _
  have hdD : k ^ 3 ≤ numBlocks (k ^ 3) R := Nat.le_self_pow (Nat.pow_pos (by decide)).ne' _
  exact ⟨{
    H := H
    R := R
    h := h
    a := a
    s := s
    k := k
    d := k ^ 3
    D := numBlocks (k ^ 3) R
    B := blockSize (k ^ 3) R 0
    c := (k ^ 3) ^ 2
    R_eq := hR
    h_eq := hh
    a_eq := ha
    s_eq := hs
    d_eq := rfl
    D_eq := rfl
    B_eq := rfl
    H_ge := hH
    h_pos := by omega
    a_pos := ha ▸ Nat.mul_pos (by omega) (by omega)
    d_ge := by omega
    a_small := by omega
    s_small := by omega
    h_small := by omega
    k_big := by omega
    exponent := by
      have h1 : (5 : ℝ) ≤ h := by exact_mod_cast hh5
      have h2 := mul_le_mul_of_nonneg_right hεH (Nat.cast_nonneg (α := ℝ) h)
      rw [ha]
      push_cast
      linarith
    hit_count := hit_count_of_large (by omega) (by omega) heh (by rw [he, numBlocks])
    uniform_width := uniform_width_of_large (by omega)
    c_le := Nat.pow_le_pow_right (by omega) (by omega)
    c_small := by
      have h1 : 16 ≤ (k ^ 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by decide) (k ^ 3))
      calc
        16 * (k ^ 3) ^ 2 ≤ (k ^ 3) ^ 3 * (k ^ 3) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = (k ^ 3) ^ 5 := (Nat.pow_add _ 3 2).symm
    decoder := decoder_of_large (e := e) (by omega) (by omega) (by rw [he, numBlocks]) }⟩

end SixCycle
