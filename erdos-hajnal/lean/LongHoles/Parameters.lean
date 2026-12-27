module

public import LongHoles.Degree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The parameters

All parameters are explicit functions of one integer `a`. The size `m a` of the alphabet satisfies
`log (m a) ≤ a ^ 85`. All inequalities hold for `10 ^ 27 ≤ a`.
-/

@[expose] public section

namespace LongHoles.Nine.Num

/-- The largest number of elements of a label. -/
def s (a : ℕ) : ℕ := 3 * a + 9
/-- The size of the blocks. -/
def k (a : ℕ) : ℕ := a ^ 4
/-- The number of blocks. -/
def t (a : ℕ) : ℕ := 100 * a ^ 2
/-- The length of the words. -/
def d (a : ℕ) : ℕ := 200 * a ^ 6
def ρ (a : ℕ) : ℕ := s a ^ 9
/-- A bound for the number of values that belong to one label. -/
def L (a : ℕ) : ℕ := ρ a * ((s a + 1) * d a)
def μ (a : ℕ) : ℕ := 40 * a * (L a + 1)
def p (a : ℕ) : ℕ := d a ^ 9
def r (a : ℕ) : ℕ := (3 * d a) ^ (2 * d a)
/-- The number of points of the grid. -/
def q (a : ℕ) : ℕ := r a ^ p a
def B (a : ℕ) : ℕ := q a ^ (L a + 1)
/-- The size of the alphabet. -/
def m (a : ℕ) : ℕ := q a ^ μ a
def M (a : ℕ) : ℕ := 4 * d a ^ 2 * μ a

variable {a : ℕ}

section

variable (ha : 10 ^ 27 ≤ a)
include ha

theorem a_ge : 1000 ≤ a := le_trans (by norm_num) ha

theorem a_pos : 0 < a := by have := a_ge ha; omega

omit ha in
theorem a_le_d : a ≤ a ^ 6 := Nat.le_self_pow (by norm_num) a

omit ha in
theorem d_ge : 200 * a ≤ d a := Nat.mul_le_mul_left _ ((a_le_d (a := a)))

theorem d_pos : 0 < d a := by have := a_ge ha; have := (d_ge (a := a)); omega

theorem s_lt_d : s a < d a := by
  have := a_ge ha
  have := (d_ge (a := a))
  unfold s
  omega

theorem ρ_pos : 0 < ρ a := Nat.pow_pos (by unfold s; omega)

theorem p_pos : 0 < p a := Nat.pow_pos (d_pos ha)

omit ha in
theorem dvd_p : 2 * d a ∣ p a := by
  refine ⟨100 * a ^ 6 * d a ^ 7, ?_⟩
  have h : d a = 2 * (100 * a ^ 6) := by unfold d; ring
  calc
    p a = d a * d a * d a ^ 7 := by unfold p; ring
    _ = 2 * (100 * a ^ 6) * d a * d a ^ 7 := by rw [← h]
    _ = _ := by ring

theorem base_le_r : (3 * d a) ^ 9 ≤ r a :=
  Nat.pow_le_pow_right (by have := d_pos ha; omega) (by have := (d_ge (a := a)); have := a_ge ha; omega)

theorem p_lt_r : p a < r a := by
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left ?_ (by norm_num)) (base_le_r ha)
  have := d_pos ha
  omega

theorem r_ge : 2 ≤ r a := by have := p_pos ha; have := p_lt_r ha; omega

theorem r_le_q : r a ≤ q a := Nat.le_self_pow (p_pos ha).ne' _

theorem p_lt_q : p a < q a := (p_lt_r ha).trans_le (r_le_q ha)

theorem q_pos : 0 < q a := by have := r_ge ha; have := r_le_q ha; omega

omit ha in
theorem q_le_B : q a ≤ B a := Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem B_pos : 0 < B a := Nat.pow_pos (q_pos ha)

theorem μ_pos : 0 < μ a := Nat.mul_pos (Nat.mul_pos (by norm_num) (a_pos ha)) (Nat.succ_pos _)

theorem q_le_m : q a ≤ m a := Nat.le_self_pow (μ_pos ha).ne' _

theorem m_gt : 1 < m a := by
  have := r_ge ha
  have := r_le_q ha
  have := q_le_m ha
  omega

theorem d_lt_m : d a < m a := by
  have h1 : d a ≤ p a := Nat.le_self_pow (by norm_num) _
  exact lt_of_le_of_lt h1 ((p_lt_q ha).trans_le (q_le_m ha))

theorem L_le_μ : L a + 1 ≤ μ a :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (a_pos ha))

omit ha in
theorem B_pow : B a ^ (40 * a) = m a := by
  unfold B m μ
  rw [← Nat.pow_mul, Nat.mul_comm (L a + 1)]

theorem s_le : s a + 1 ≤ 4 * a := by have := a_ge ha; unfold s; omega

theorem L_le : L a + 1 ≤ 2 * ((4 * a) ^ 10 * d a) := by
  have h1 : L a ≤ (4 * a) ^ 10 * d a := by
    calc
      L a = s a ^ 9 * (s a + 1) * d a := by unfold L ρ; ring
      _ ≤ (4 * a) ^ 9 * (4 * a) * d a := by
        have := s_le ha
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) this)
      _ = _ := by ring
  have h2 : 0 < (4 * a) ^ 10 * d a :=
    Nat.mul_pos (Nat.pow_pos (by have := a_pos ha; omega)) (d_pos ha)
  omega

theorem hits : d a * M a < (k a).choose 9 := by
  have hk : 1000 ≤ k a := (a_ge ha).trans (Nat.le_self_pow (by norm_num) a)
  have hfac := Nat.pow_sub_le_descFactorial (k a) 9
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hfac
  have h1 : k a ^ 9 ≤ 2 ^ 9 * (Nat.factorial 9 * (k a).choose 9) := by
    calc
      k a ^ 9 ≤ (2 * (k a + 1 - 9)) ^ 9 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ 9 * (k a + 1 - 9) ^ 9 := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hfac
  have h2 : 2 ^ 9 * Nat.factorial 9 * (d a * M a) < k a ^ 9 := by
    calc
      2 ^ 9 * Nat.factorial 9 * (d a * M a) =
          2 ^ 9 * Nat.factorial 9 * 160 * a * d a ^ 3 * (L a + 1) := by unfold M μ; ring
      _ ≤ 2 ^ 9 * Nat.factorial 9 * 160 * a * d a ^ 3 * (2 * ((4 * a) ^ 10 * d a)) :=
        Nat.mul_le_mul_left _ (L_le ha)
      _ = (2 ^ 9 * Nat.factorial 9 * 160 * 2 * 4 ^ 10 * 200 ^ 4) * a ^ 35 := by unfold d; ring
      _ < a * a ^ 35 := by
        refine Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ?_ ha) (Nat.pow_pos (a_pos ha))
        norm_num [Nat.factorial]
      _ = k a ^ 9 := by unfold k; ring
  have h3 : 2 ^ 9 * Nat.factorial 9 * (d a * M a) < 2 ^ 9 * Nat.factorial 9 * (k a).choose 9 := by
    rw [Nat.mul_assoc (2 ^ 9) (Nat.factorial 9) ((k a).choose 9)]
    exact h2.trans_le h1
  exact Nat.lt_of_mul_lt_mul_left h3

theorem small : (4 * d a ^ t a) ^ 2 * m a ^ (2 * d a) <
    (B a ^ 2) ^ t a * (m a ^ (d a - 2 * a - 1)) ^ 2 := by
  have hm := m_gt ha
  have hd := (d_ge (a := a))
  have hd0 := d_pos ha
  have h1000 := a_ge ha
  have h1 : (4 * d a ^ t a) ^ 2 ≤ m a := by
    have h4 : 4 ≤ 3 * d a := by omega
    calc
      (4 * d a ^ t a) ^ 2 ≤ (3 * d a * (3 * d a) ^ t a) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul h4 (Nat.pow_le_pow_left (by omega) _)) _
      _ = (3 * d a) ^ (2 * (t a + 1)) := by ring
      _ ≤ (3 * d a) ^ (2 * d a) := by
        refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ?_)
        have h26 : a ^ 2 ≤ a ^ 6 := Nat.pow_le_pow_right (a_pos ha) (by norm_num)
        have h6 := (a_le_d (a := a))
        unfold t d
        omega
      _ ≤ m a := (r_le_q ha).trans (q_le_m ha)
  have h2 : (B a ^ 2) ^ t a = m a ^ (5 * a) := by
    rw [← (B_pow (a := a)), ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    unfold t
    ring
  rw [h2, ← Nat.pow_mul, ← Nat.pow_add]
  calc
    _ ≤ m a * m a ^ (2 * d a) := Nat.mul_le_mul_right _ h1
    _ = m a ^ (2 * d a + 1) := by ring
    _ < _ := Nat.pow_lt_pow_right hm (by omega)

theorem code : 2 * m a * (d a ^ 9 * (m a ^ 9 * (r a ^ p a) ^ (ρ a * ((s a + 1) * d a) + d a))) ≤
    m a ^ 20 := by
  have hm := m_gt ha
  have h1 : d a ^ 9 ≤ m a := ((p_lt_q ha).trans_le (q_le_m ha)).le
  have h2 : (r a ^ p a) ^ (ρ a * ((s a + 1) * d a) + d a) ≤ m a := by
    change q a ^ (L a + d a) ≤ q a ^ μ a
    refine Nat.pow_le_pow_right (q_pos ha) ?_
    have h3 : d a ≤ L a := by
      unfold L
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (ρ_pos ha))
    have h4 : 2 * (L a + 1) ≤ μ a :=
      Nat.mul_le_mul_right _ (by have := a_pos ha; omega)
    omega
  calc
    _ ≤ m a * m a * (m a * (m a ^ 9 * m a)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2))
    _ = m a ^ 13 := by ring
    _ ≤ m a ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- All numerical conditions of the degree estimate are satisfied. -/
theorem budget : Budget a (d a) (k a) (t a) (s a) (ρ a) (p a) (m a) (r a) (B a) (M a) where
  hapos := a_pos ha
  hm1 := m_gt ha
  hd := by have := (d_ge (a := a)); have := a_pos ha; omega
  hs := le_rfl
  hsd := s_lt_d ha
  hρ := Nat.choose_le_pow _ _
  hp := p_pos ha
  hdvd := (dvd_p (a := a))
  hr := le_rfl
  hk := Nat.pow_pos (a_pos ha)
  hBpos := B_pos ha
  hD := by rw [← Nat.pow_mul, ← (B_pow (a := a))]; exact Nat.pow_le_pow_right (B_pos ha) (by omega)
  hc := by
    rw [← Nat.pow_succ, ← (B_pow (a := a))]
    exact Nat.pow_le_pow_right (B_pos ha) (by have := a_pos ha; omega)
  hhits := hits ha
  hblocks := by
    have h1 : k a * t a = 100 * a ^ 6 := by unfold k t; ring
    have h2 := (a_le_d (a := a))
    rw [h1]
    unfold d
    omega
  hex := by
    have h1 : 4 * t a * d a ≤ B a := by
      refine le_trans ?_ ((base_le_r ha).trans ((r_le_q ha).trans ((q_le_B (a := a)))))
      have h2 : 4 * t a ≤ 3 * d a := by
        have h26 : a ^ 2 ≤ a ^ 6 := Nat.pow_le_pow_right (a_pos ha) (by norm_num)
        unfold t d
        omega
      calc
        4 * t a * d a ≤ 3 * d a * (3 * d a) := Nat.mul_le_mul h2 (by omega)
        _ = (3 * d a) ^ 2 := by ring
        _ ≤ (3 * d a) ^ 9 := Nat.pow_le_pow_right (by have := d_pos ha; omega) (by norm_num)
    calc
      _ ≤ B a * B a ^ 2 * B a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = B a ^ 4 := by ring
  hsmall := small ha
  hcode := code ha

/-- The maps can be chosen. -/
theorem exists_maps : ∃ g : Maps (d a) (s a) (m a) (p a) (r a),
    KeyUniform (B a) (M a) (r a ^ (p a - p a / (2 * d a))) g := by
  have hr0 : 0 < r a := by have := r_ge ha; omega
  have : Nonempty (Fin (p a) → Fin (r a)) := ⟨fun _ => ⟨0, hr0⟩⟩
  refine exists_keyUniform (q := q a) (ρ := ρ a) ?_ (Nat.choose_le_pow _ _) (d_pos ha) le_rfl
    ?_ ?_ (Nat.pow_pos hr0)
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl
  · have h1 : 2 ^ (p a * μ a) ≤ m a := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (r_ge ha) _) _
    refine lt_of_lt_of_le ?_ h1
    have h2 : d a ≤ p a := Nat.le_self_pow (by norm_num) _
    have h3 : 4 ≤ μ a := by
      have : 1 ≤ L a + 1 := Nat.succ_pos _
      have h4 : 40 * a * 1 ≤ μ a := Nat.mul_le_mul_left _ this
      have := a_pos ha
      omega
    calc
      2 ^ d a * d a * 2 ^ (2 * d a ^ 9) < 2 ^ d a * 2 ^ d a * 2 ^ (2 * d a ^ 9) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self
          (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
      _ = 2 ^ (d a + d a + 2 * p a) := by rw [← Nat.pow_add, ← Nat.pow_add]; rfl
      _ ≤ 2 ^ (p a * μ a) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := Nat.mul_le_mul_left (p a) h3
        omega
  · obtain ⟨c, hc⟩ := (dvd_p (a := a))
    have h2d : 0 < 2 * d a := by have := d_pos ha; omega
    have hdiv : p a / (2 * d a) = c := by rw [hc, Nat.mul_div_cancel_left c h2d]
    rw [hdiv]
    have hle : c ≤ p a := by rw [hc]; exact Nat.le_mul_of_pos_left c h2d
    refine le_of_eq ?_
    unfold m q
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    congr 1
    have h1 : p a * μ a * (d a * B a + d a * B a) = c * (B a * M a) := by
      unfold M
      calc
        _ = (2 * d a * c) * μ a * (2 * d a * B a) := by rw [← hc]; ring
        _ = _ := by ring
    rw [← Nat.mul_assoc, h1, ← Nat.add_mul, Nat.add_sub_cancel' hle]

/-- The set of words is large. -/
theorem words_large {N : ℕ}
    (h : m a ^ d a ≤ (p a * r a ^ 2 + 1) ^ (d a ^ 9 * ((s a + 1) * (d a * d a))) * N) :
    m a ^ (d a - 1) ≤ N := by
  have hr := r_ge ha
  have hpr := p_lt_r ha
  have hbase : p a * r a ^ 2 + 1 ≤ r a ^ 3 := by
    have h1 : 1 ≤ r a ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      p a * r a ^ 2 + 1 ≤ p a * r a ^ 2 + r a ^ 2 := Nat.add_le_add_left h1 _
      _ = (p a + 1) * r a ^ 2 := by ring
      _ ≤ r a * r a ^ 2 := Nat.mul_le_mul_right _ hpr
      _ = r a ^ 3 := by ring
  have hexp : 3 * (d a ^ 9 * ((s a + 1) * (d a * d a))) ≤ p a * μ a := by
    have h1 : 3 * d a ≤ 40 * a * ρ a := by
      have h9 : a ^ 9 ≤ ρ a := Nat.pow_le_pow_left (by unfold s; omega) _
      have h69 : a ^ 6 ≤ a ^ 9 := Nat.pow_le_pow_right (a_pos ha) (by norm_num)
      calc
        3 * d a = 600 * a ^ 6 := by unfold d; ring
        _ ≤ 40 * a * ρ a := Nat.mul_le_mul (by have := a_ge ha; omega) (h69.trans h9)
    calc
      _ = p a * ((s a + 1) * d a * (3 * d a)) := by unfold p; ring
      _ ≤ p a * ((s a + 1) * d a * (40 * a * ρ a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = p a * (40 * a * L a) := by unfold L; ring
      _ ≤ p a * μ a := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hden : (p a * r a ^ 2 + 1) ^ (d a ^ 9 * ((s a + 1) * (d a * d a))) ≤ m a := by
    calc
      _ ≤ (r a ^ 3) ^ (d a ^ 9 * ((s a + 1) * (d a * d a))) := Nat.pow_le_pow_left hbase _
      _ = r a ^ (3 * (d a ^ 9 * ((s a + 1) * (d a * d a)))) := (Nat.pow_mul _ _ _).symm
      _ ≤ r a ^ (p a * μ a) := Nat.pow_le_pow_right (by omega) hexp
      _ = m a := Nat.pow_mul _ _ _
  have hm0 : 0 < m a := by have := m_gt ha; omega
  apply Nat.le_of_mul_le_mul_left _ hm0
  calc
    m a * m a ^ (d a - 1) = m a ^ d a := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (d_pos ha)]
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_right _ hden

theorem clique_le : ((r a ^ p a) ^ ρ a) ^ s a ≤ m a := by
  rw [← Nat.pow_mul]
  change q a ^ (ρ a * s a) ≤ q a ^ μ a
  refine Nat.pow_le_pow_right (q_pos ha) (le_trans ?_ ((Nat.le_succ _).trans (L_le_μ ha)))
  refine Nat.mul_le_mul_left _ ((Nat.le_succ _).trans ?_)
  exact Nat.le_mul_of_pos_right _ (d_pos ha)

end

end LongHoles.Nine.Num
