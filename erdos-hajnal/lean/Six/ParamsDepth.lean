module

public import Six.Params

/-! Numerical consequences for choosing the active depth and sampling. -/

@[expose] public section
namespace Six.Outer

variable {ε : ℝ} (p : Outer ε)

theorem hit_count_for {j : ℕ} (hj : p.h ≤ j) (hj' : j ≤ 2*p.h) :
    p.M*(p.D+1)*p.D^2 < p.k.choose j := by
  have hsmall := p.h_small
  refine lt_of_lt_of_le p.enough_hits ?_
  induction hj with
  | refl => exact le_rfl
  | @step r _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Number of rows to add to the already fixed rows. The resulting labels all
have the same depth, and even the smallest allowed binomial count suffices. -/
theorem pick_depth {i : ℕ} (hi : i ≤ 3*p.a) :
    ∃ t j : ℕ, 1 ≤ t ∧ t ≤ p.R ∧ p.h ≤ j ∧ j < 2*p.h ∧ i+j = t*p.h ∧
      p.M*(p.D+1)*p.D^2 < p.k.choose j := by
  have hh := p.h_pos
  have hd : i / p.h * p.h + i % p.h = i := Nat.div_add_mod' i p.h
  have hr := Nat.mod_lt i hh
  have h : ∃ t j : ℕ, 1 ≤ t ∧ p.h ≤ j ∧ j < 2*p.h ∧ i+j = t*p.h := by
    by_cases h0 : i % p.h = 0
    · refine ⟨i/p.h+1,p.h,Nat.succ_pos _,le_rfl,by omega,?_⟩
      rw [Nat.add_mul]
      omega
    · refine ⟨i/p.h+2,2*p.h - i % p.h,Nat.succ_pos _,by omega,by omega,?_⟩
      rw [Nat.add_mul]
      omega
  obtain ⟨t,j,ht,hj,hj',he⟩ := h
  have hR : t ≤ p.R := by
    apply Nat.le_of_mul_le_mul_right _ hh
    rw [← he, ← p.s_eq, ← p.s_large]
    have := p.h_le_a
    omega
  exact ⟨t,j,ht,hR,hj,hj',he,p.hit_count_for hj hj'.le⟩

theorem enough_for_sampling : 3*p.h+5 < p.a ∧ 4*p.a < p.d := by
  have := p.h_pos
  have := p.a_large
  have := p.a_small
  omega

end Six.Outer

