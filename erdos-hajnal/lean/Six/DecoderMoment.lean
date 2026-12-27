module

public import Six.DecoderCount

/-!
# One batch of decoder trials

A single trial reads one entry per parent. Two trials can read an entry in
common only at a coordinate at which their choices agree. The exact first moment
and this overlap bound for the second moment give at least half of all tables.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Six.Decoder

variable {A I P C : Type}
variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype P]
    [Fintype C] [DecidableEq C]

/-- The keys read by one trial of the batch. -/
def queried (k : (A → C) → A → I) (x : A → C) : Finset I :=
  univ.image (k x)

def Separates (k : (A → C) → A → I) : Prop :=
  ∀ x y u v, k x u = k y v → u = v ∧ x u = y v

def trial (k : (A → C) → A → I) (p : P) (x : A → C) (d : I → P) : Prop :=
  ∀ i ∈ queried k x, d i = p

variable {k : (A → C) → A → I}

omit [DecidableEq A] [Fintype I] [Fintype C] [DecidableEq C] in
theorem queried_card (hk : Separates k) (x : A → C) :
    #(queried k x) = Fintype.card A := by
  rw [queried, card_image_of_injective, card_univ]
  exact fun u v h => (hk x x u v h).1

omit [DecidableEq A] [Fintype I] [Fintype C] in
theorem overlap (hk : Separates k) (x y : A → C) :
    #(queried k x ∩ queried k y) ≤ #{u | x u = y u} := by
  refine le_trans (b := #((univ.filter fun u => x u = y u).image (k x)))
    (card_le_card ?_) card_image_le
  intro i hi
  obtain ⟨hl,hr⟩ := mem_inter.mp hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hl
  obtain ⟨v,_,hv⟩ := mem_image.mp hr
  obtain ⟨rfl,he⟩ := hk x y u v hv.symm
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

omit [DecidableEq A] [Fintype C] [DecidableEq C] in
theorem one_count (hk : Separates k) (p : P) (x : A → C) :
    mass (trial k p x) * Fintype.card P ^ Fintype.card A = Fintype.card (I → P) := by
  rw [← queried_card hk x]
  exact mass_at (queried k x) p

omit [DecidableEq A] [Fintype C] in
theorem pair_count (hk : Separates k) (p : P) (x y : A → C) :
    mass (fun d => trial k p x d ∧ trial k p y d) * (Fintype.card P ^ Fintype.card A)^2 ≤
      Fintype.card (I → P) * Fintype.card P ^ #{u | x u = y u} := by
  let : Nonempty P := ⟨p⟩
  have hc := card_union_add_card_inter (queried k x) (queried k y)
  rw [queried_card hk, queried_card hk] at hc
  have he : mass (fun d => trial k p x d ∧ trial k p y d) *
      Fintype.card P ^ #(queried k x ∪ queried k y) = Fintype.card (I → P) := by
    simpa only [trial, forall_mem_union] using mass_at (queried k x ∪ queried k y) p
  rw [sq, ← pow_add, ← hc, pow_add, ← mul_assoc, he]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (overlap hk x y))

theorem sum_diag (x : A → C) (p : ℕ) :
    ∑ y : A → C, p ^ #{u | x u = y u} ≤ (Fintype.card C + p) ^ Fintype.card A := by
  let g (u : A) (c : C) := 1 + if x u = c then p else 0
  calc
    _ ≤ ∑ y : A → C, ∏ u : A, g u (y u) := by
      refine sum_le_sum fun y _ => ?_
      rw [← prod_const, prod_filter]
      refine prod_le_prod fun u _ => ?_
      by_cases h : x u = y u <;> simp [g, h]
    _ = ∏ u : A, ∑ c : C, g u c := (Fintype.prod_sum g).symm
    _ = _ := by simp [g, sum_add_distrib]

/-- Number of successful trials at a table. -/
def tally (k : (A → C) → A → I) (p : P) (d : I → P) : ℕ :=
  ∑ x : A → C, bit (trial k p x d)

omit [DecidableEq C] in
theorem first (hk : Separates k) (p : P) :
    (∑ d : I → P, tally k p d) * Fintype.card P ^ Fintype.card A =
       Fintype.card (A → C) * Fintype.card (I → P) := by
  unfold tally
  rw [sum_comm, sum_mul]
  exact sum_const_nat (fun x _ => one_count hk p x) |>.trans (by rw [card_univ])

theorem second (hk : Separates k) (p : P)
    (hc : 4 * Fintype.card P * (Fintype.card A + 1) < Fintype.card C) :
    (∑ d : I → P, tally k p d ^ 2) * (Fintype.card P ^ Fintype.card A)^2 ≤
      2 * Fintype.card (A → C)^2 * Fintype.card (I → P) := by
  have he (d : I → P) :
      tally k p d ^ 2 = ∑ x : A → C, ∑ y : A → C, bit (trial k p x d ∧ trial k p y d) := by
    unfold tally
    rw [sq, sum_mul]
    simp_rw [mul_sum, bit_and]
  simp_rw [he]
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _x : A → C, Fintype.card (I → P) * (2 * Fintype.card C ^ Fintype.card A) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm, sum_mul]
      calc
        _ ≤ ∑ y : A → C, Fintype.card (I → P) * Fintype.card P ^ #{u | x u = y u} :=
          sum_le_sum fun y _ => pair_count hk p x y
        _ ≤ _ := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ ((sum_diag x _).trans (pow_le_double hc))
    _ = _ := by rw [sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun (α := A)]; ring


/-- Cauchy--Schwarz converts the estimates into the required count. -/
theorem half (hk : Separates k) (p : P)
    (hc : 4 * Fintype.card P * (Fintype.card A + 1) < Fintype.card C) :
    2 * mass (fun d => ¬ ∃ x, trial k p x d) ≤ Fintype.card (I → P) := by
  let : Nonempty P := ⟨p⟩
  let : Nonempty C := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hc)
  let wins (d : I → P) := ∃ x, trial k p x d
  have hcs : (∑ d, tally k p d) ^ 2 ≤ mass wins * ∑ d, tally k p d ^ 2 := by
    have he (d : I → P) : bit (wins d) * tally k p d = tally k p d := by
      by_cases h : wins d
      · simp [bit,h]
      · have hh : ∀ x, ¬ trial k p x d := not_exists.mp h
        simp [tally,bit,hh]
    have he' (d : I → P) : bit (wins d) ^ 2 = bit (wins d) := by
      by_cases h : wins d <;> simp [bit,h]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun d => bit (wins d)) (tally k p)
    simpa only [he,he',mass] using h
  have main : Fintype.card (I → P) ≤ 2 * mass wins := by
    have hpos : 0 < Fintype.card (A → C)^2 * Fintype.card (I → P) :=
      Nat.mul_pos (Nat.pow_pos Fintype.card_pos) Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = (Fintype.card (A → C) * Fintype.card (I → P)) ^ 2 := by ring
      _ = (∑ d, tally k p d)^2 * (Fintype.card P ^ Fintype.card A)^2 := by
        rw [← first hk p, mul_pow]
      _ ≤ (mass wins * ∑ d, tally k p d ^ 2) * (Fintype.card P ^ Fintype.card A)^2 :=
        Nat.mul_le_mul_right _ hcs
      _ ≤ mass wins * (2 * Fintype.card (A → C)^2 * Fintype.card (I → P)) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (second hk p hc)
      _ = _ := by ring
  have hsum := mass_add_not wins
  change 2 * mass (fun d => ¬ wins d) ≤ _
  omega

end Six.Decoder
