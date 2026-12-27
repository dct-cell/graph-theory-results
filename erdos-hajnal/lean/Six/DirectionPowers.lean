module

public import Six.DirectionCount
public import Mathlib.Tactic.Positivity

/-! Explicit arithmetic for the key-selection union bound. -/

@[expose] public section
namespace Six.Direction

/-- The linear term of the binomial expansion. -/
private theorem block (m q : ℕ) (hq : 0 < q) :
    m * (q - 1) ^ (m * q) ≤ q ^ (m * q) := by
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
  rw [← Nat.mul_assoc, Nat.mul_comm q m]
  have h := first (q - 1) (m * q)
  rw [Nat.sub_add_cancel hq] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private theorem many_blocks {r z L m : ℕ} (hz : 0 < z) (h : r * z * L ≤ m) :
    r ^ L * (z - 1) ^ m ≤ z ^ m := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
  rw [ha, pow_add, pow_add z, ← mul_assoc, pow_mul, ← mul_pow]
  have h' := Nat.pow_le_pow_left (block r z hz) L
  rw [← pow_mul] at h'
  exact Nat.mul_le_mul h' (Nat.pow_le_pow_left (Nat.sub_le z 1) _)

theorem certificates_le {p m i j q n t : ℕ} (hp : p ≤ q) (hm : m ≤ q)
    (hq : 0 < q) (hn : n ≤ q ^ 2) (ht : 0 < t) :
    certificates p m i j q n t ≤ q ^ ((i + 2*j + 6) * t) := by
  have hbase : n * q ^ j ≤ q ^ (2+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hn
  let a := q ^ (2+j)
  calc
    certificates p m i j q n t ≤ q * (q * (q ^ i * (a ^ t * a ^ t))) :=
      Nat.mul_le_mul hp (Nat.mul_le_mul hm (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_left hbase _))))
    _ = q ^ (i + 2 + (2+j)*t + (2+j)*t) := by
      unfold a
      rw [pow_add, pow_add, pow_add, pow_mul]
      ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hq
      have hh : i+2 ≤ (i+2)*t := by simpa using Nat.mul_le_mul_left (i+2) ht
      calc
        _ ≤ (i+2)*t + (2+j)*t + (2+j)*t := Nat.add_le_add_right (Nat.add_le_add_right hh _) _
        _ = _ := by ring

theorem keyCost_of_powers {p m i j n t z r E : ℕ}
    (hr : 1 < r) (hz : 0 < z) (ht : 0 < t)
    (hp : p ≤ r ^ E) (hm : m ≤ r ^ E) (hn : n ≤ (r ^ E)^2)
    (budget : r * z * (E * (i + 2*j + 6) + 1) ≤ t) :
    KeyCost p m i j (r ^ E) n t z := by
  have hcert := certificates_le (i := i) (j := j) hp hm (by positivity) hn ht
  let L := (E * (i+2*j+6) + 1) * t
  have hlt : certificates p m i j (r ^ E) n t < r ^ L := by
    refine lt_of_le_of_lt hcert ?_
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right hr
    unfold L
    rw [Nat.add_mul (E * (i+2*j+6)) 1 t, Nat.one_mul, Nat.mul_assoc E]
    omega
  have hm' : r * z * L ≤ t*t := by
    unfold L
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ budget
  unfold KeyCost
  by_cases hw : (z-1)^(t*t) = 0
  · rw [hw, mul_zero]
    exact Nat.pow_pos hz
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hw))
    (many_blocks hz hm')

theorem sides_fit {r n : ℕ} (hr : 6 ≤ r) (hn : 0 < n) :
    let t := r ^ (5 * n)
    t + t + t*t + t*t*t + t*t*t < r ^ (20 * n) := by
  let t := r ^ (5 * n)
  have ht : 6 ≤ t := hr.trans (Nat.le_self_pow (by omega) _)
  have ht1 : 1 ≤ t := by omega
  have h₁ : t ≤ t*t := by simpa using Nat.mul_le_mul_left t ht1
  have h₂ : t*t ≤ t*t*t := by simpa using Nat.mul_le_mul_left (t*t) ht1
  have h₃ : 0 < t*t*t := by omega
  change t + t + t*t + t*t*t + t*t*t < r ^ (20*n)
  calc
    _ ≤ t*t*t*5 := by omega
    _ < t*t*t*t := Nat.mul_lt_mul_of_pos_left (by omega) h₃
    _ = r ^ (20*n) := by
      unfold t
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

end Six.Direction
