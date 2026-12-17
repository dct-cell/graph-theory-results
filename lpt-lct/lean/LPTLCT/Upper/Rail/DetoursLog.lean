module

public import LPTLCT.Upper.Rail.Cells
public import LPTLCT.Upper.Rail.Batching

@[expose] public section

section

noncomputable section

/-!
# Three contacts with a fifth power of the logarithmic scale

The first split of the triples gives simultaneous jumps and full disjoint
batches. The jump path pays for the former. For the latter, each batch
becomes one new detour on the jump path, with a contact per member.
The two paths are compared at the same logarithmic scale.
-/

namespace PolyRail

open SimpleGraph Finset LargeTransversals.Upper LargeTransversals.Upper.Rail

/-- An end-to-end path of length at least the total detour weight divided
by the stated loss. The ambient bound `N` may exceed the number of detours. -/
def ThreeGoal : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {x y : V} {N w L : ℕ} {P : G.Walk x y},
    P.IsPath → Fintype.card I ≤ N → 2 ≤ L → 3*N ≤ 2^L → ∀ D : Detours P I 3 w,
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ 10^7 * L^5 * Q.length

section Positions

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {P : G.Walk x y} {h w : ℕ}

theorem positions_injective (D : Detours P I h w) : Function.Injective D.pos := by
  intro i j eq
  have same := congrArg P.getVert eq
  rw [Detours.pos, Detours.pos, P.getVert_support_idxOf (D.onPath _ _),
    P.getVert_support_idxOf (D.onPath _ _)] at same
  exact D.inj same

variable [Fintype I]

private theorem available (D : Detours P I h w) (S : Finset I) :
    P.support.toFinset ∪ S.biUnion D.outer ⊆ D.allowed := by
  apply union_subset_union Subset.rfl
  intro v hv
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩

variable [Fintype V] [DecidableEq I]

/-- Realize the selected labels by their prescribed pairs of contacts. -/
theorem realize_pattern (hp : P.IsPath) (D : Detours P I h w) (p : Pattern D.pos) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * p.used.card ≤ Q.length := by
  obtain ⟨Q, hQ, sub, bound, _⟩ :=
    overlay hp (Attach.selected D p.used p.take p.distinct) p.woven
  rw [Attach.selected_allowed] at sub
  rw [Fintype.card_coe] at bound
  exact ⟨Q, hQ, sub.trans (available D p.used), bound⟩

/-- Many contacts suffice for a loss quadratic in the logarithmic scale. -/
theorem many_of_pattern (main : ManyPattern) {L : ℕ}
    (hL : 1 ≤ L) (large : 128 * L^2 ≤ h) (size : Fintype.card I * h ≤ 2^L)
    (hp : P.IsPath) (D : Detours P I h w) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ 10^4 * L^2 * Q.length := by
  obtain ⟨p, used⟩ := main D.pos (positions_injective D) hL large size
  obtain ⟨Q, hQ, sub, len⟩ := realize_pattern hp D p
  refine ⟨Q, hQ, sub, ?_⟩
  calc
    _ ≤ w * (10^4 * L^2 * p.used.card) := Nat.mul_le_mul_left _ used
    _ = 10^4 * L^2 * (w * p.used.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ len

end Positions

private theorem batch_mass {I : Type} [Fintype I] [DecidableEq I]
    {z : I → Fin 3 → ℕ} {h L : ℕ} (r : Sparse.Gaps z h L) :
    Fintype.card r.L * h ≤ Fintype.card I := by
  rw [Fintype.card_coe]
  calc
    _ = ∑ _ ∈ r.L, h := by rw [sum_const, smul_eq_mul]
    _ = ∑ g ∈ r.L, g.card := sum_congr rfl fun g hg => (r.groups g hg).1.symm
    _ = (r.L.biUnion id).card := by rw [card_biUnion r.disjoint]; rfl
    _ ≤ _ := card_le_univ _

private theorem combine {L m w j b R : ℕ} (hL : 2 ≤ L)
    (mass : m ≤ 2 * L * (128 * L^2) * (j+b)) (jumps : w*j ≤ R)
    (batches : w*b ≤ 10^4 * L^2 * R) :
    w*m ≤ 10^7 * L^5 * R := by
  have grow : 1 ≤ L^2 := one_le_pow₀ (by omega)
  have cap : 1 + 10^4 * L^2 ≤ 10001 * L^2 := by omega
  calc
    _ ≤ w * (2 * L * (128 * L^2) * (j+b)) := Nat.mul_le_mul_left _ mass
    _ = 2 * L * (128 * L^2) * (w*j + w*b) := by ring
    _ ≤ 2 * L * (128 * L^2) * (R + 10^4 * L^2 * R) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add jumps batches)
    _ = 2 * L * (128 * L^2) * (1 + 10^4 * L^2) * R := by ring
    _ ≤ 2 * L * (128 * L^2) * (10001 * L^2) * R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
    _ = 2560256 * L^5 * R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- A single batching step followed by the repeated-contact lemma. -/
theorem three_of_many (main : ManyPattern) : ThreeGoal := by
  intro V I _ _ _ _ G x y N w L P hp size hL scale D
  have large : 2 ≤ 128 * L^2 := by
    have : 1 ≤ L^2 := one_le_pow₀ (by omega)
    omega
  obtain ⟨r⟩ := Sparse.gaps (fun i a => D.pos (i,a)) (positions_injective D)
    large hL (by omega)
  obtain ⟨Q, hQ, sub, jump, keep, skip⟩ := jump_gaps hp D r
  obtain ⟨E, incl⟩ := batches_detours hp D r sub keep skip
  have fit := (batch_mass r).trans (size.trans (by omega : N ≤ 2^L))
  obtain ⟨U, hU, inside, bound⟩ := many_of_pattern main (by omega : 1 ≤ L) le_rfl fit hQ E
  rw [Fintype.card_coe] at bound
  rcases le_total Q.length U.length with le | le
  · exact ⟨U, hU, inside.trans incl, combine hL r.count (jump.trans le) bound⟩
  · exact ⟨Q, hQ, sub.trans (available D r.J), combine hL r.count jump
      (bound.trans (Nat.mul_le_mul_left _ le))⟩

end PolyRail

end

end

section

noncomputable section

/-!
# Explicit scales for the three-contact path

The first two specializations avoid any real-valued logarithm and hold at
zero as well. The last gives a uniform choice of constant in the older
power-loss interface.
-/

namespace PolyRail

open SimpleGraph Finset LargeTransversals.Upper.Rail

section Finite

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {N k w : ℕ}

/-- Use the least admissible dyadic depth for the given ambient bound. -/
theorem ThreeGoal.at_ambient (main : ThreeGoal)
    (hp : P.IsPath) (size : Fintype.card I ≤ N) (D : Detours P I 3 w) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ 10^7 * (max 2 (Nat.clog 2 (3*N)))^5 * Q.length :=
  main hp size (le_max_left _ _) ((Nat.le_pow_clog (by decide : 1 < 2) (3*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))) D

/-- For at most `k^3` detours, take three copies of the usual logarithmic
scale `Nat.log 2 k + 1` and two extra levels. -/
theorem ThreeGoal.at_cube (main : ThreeGoal)
    (hp : P.IsPath) (size : Fintype.card I ≤ k^3) (D : Detours P I 3 w) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ 10^7 * (3*(Nat.log 2 k + 1) + 2)^5 * Q.length := by
  apply main hp size (by omega : 2 ≤ 3*(Nat.log 2 k + 1) + 2) _ D
  have hk : k ≤ 2^(Nat.log 2 k + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  calc
    _ ≤ 2^2 * (2^(Nat.log 2 k + 1))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_comm 2, Nat.mul_comm _ 3]

end Finite

/-- An explicit constant for the power-loss version of the result. -/
theorem ThreeGoal.power (main : ThreeGoal) {ε : ℝ} (pos : 0 < ε) {b : ℕ}
    (exponent : 5 ≤ ε * b) :
    Three ε (10^7 * (2 + 2 * (b : ℝ))^5)⁻¹ := by
  intro V I _ _ _ _ G x y N w P hp size D
  rcases Nat.eq_zero_or_pos N with zero | hN
  · have empty : Fintype.card I = 0 := by omega
    exact ⟨P, hp, subset_union_left, by simp [empty, zero, Real.zero_rpow pos.ne']⟩
  have base : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let z := (N : ℝ) ^ (ε / 5)
  have hz : 1 ≤ z := Real.one_le_rpow base (by positivity)
  let t := ⌈z⌉₊
  have width : N ≤ t^b := by
    have h : (N : ℝ) ≤ (t : ℝ)^b := by
      calc
        _ = (N : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ)^(ε / 5 * (b : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le base (by linarith)
        _ = z^b := Real.rpow_mul_natCast (by positivity) _ _
        _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hz) (Nat.le_ceil z) b
    exact_mod_cast h
  let L := 2 + b*t
  have scale : 3*N ≤ 2^L := by
    calc
      _ ≤ 2^2 * t^b := Nat.mul_le_mul (by decide) width
      _ ≤ 2^2 * (2^t)^b :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm t b]
  obtain ⟨Q, hQ, sub, len⟩ := main hp size (by unfold L; omega : 2 ≤ L) scale D
  have tbound : (t : ℝ) ≤ 2 * z := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hz)
    unfold t
    linarith
  have depth : (L : ℝ) ≤ (2 + 2 * (b : ℝ)) * z := by
    unfold L
    push_cast
    linarith [mul_le_mul_of_nonneg_left tbound (Nat.cast_nonneg (α := ℝ) b)]
  have exactPower : z^5 = (N : ℝ)^ε := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  refine ⟨Q, hQ, sub, ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ 10^7 * (L : ℝ)^5 * Q.length := by exact_mod_cast len
    _ ≤ 10^7 * ((2 + 2 * (b : ℝ)) * z)^5 * Q.length := by gcongr
    _ = _ := by rw [mul_pow, exactPower]; ring

/-- The uniform finite result implies the earlier detour interface at every
positive exponent, with the explicit choice `b = ⌈5 / ε⌉₊`. -/
theorem ThreeGoal.asymptotic (main : ThreeGoal) (ε : ℝ) (pos : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ Three ε c := by
  have hb : 5 ≤ ε * (⌈5 / ε⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  exact ⟨_, by positivity, main.power pos hb⟩

end PolyRail

end

end
