module

public import LPTLCT.Upper.Quantitative.Scale
public import LPTLCT.Upper.Closing.Advance

@[expose] public section

section

/-! # Explicit three-contact estimates for the current search scale

The lower bound on the power allowed for rounding already guarantees
an admissible logarithmic depth for the quantitative rail theorem.
Thus all pointwise estimates hold with the same parameter as the search.
-/

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Search Physical Physical.Rate Physical.CubeGain

variable {ξ : ℝ} {k : ℕ}

/-- The power conversion in the three-contact lemma can use the binary
digit count of the transversal number as its auxiliary integer. -/
theorem closing_depth (g : Large ξ k) : 5 ≤ loss ξ * (logK k : ℝ) := by
  have one : 1 ≤ Real.log ((k:ℝ) ^ sl ξ) := by
    have sq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at half
    have start : 1 ≤ Real.log 4 := by linarith only [half,sq]
    exact start.trans (Real.log_le_log (by norm_num)
      ((show (4:ℝ) ≤ 10^40 by norm_num).trans g.constants))
  rw [Real.log_rpow g.kpos] at one
  have base : Real.log k ≤ (logK k : ℝ) := by
    have h : (k:ℝ) ≤ (2:ℝ)^(logK k) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
    have logb := Real.log_le_log g.kpos h
    rw [Real.log_pow] at logb
    have two : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact logb.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) two)
  have wide := one.trans (mul_le_mul_of_nonneg_left base g.slpos.le)
  unfold sl η at wide
  unfold loss
  linarith only [wide]

/-- All five powers of the binary depth fit into the coefficient
allowance. This applies uniformly even when the loss varies with k. -/
theorem closing_coefficient (g : Large ξ k) :
    (k:ℝ)^(-η ξ) ≤ (10^7 * (2 + 2 * (logK k : ℝ))^5)⁻¹ := by
  rw [Real.rpow_neg g.kpos.le]
  apply (inv_le_inv₀ (Real.rpow_pos_of_pos g.kpos _) (by positivity)).mpr
  let x := (k:ℝ)^sl ξ
  have const : (10:ℝ)^7 * (4:ℝ)^5 ≤ x :=
    (show (10:ℝ)^7 * 4^5 ≤ 10^40 by norm_num).trans g.constants
  have hx : 1 ≤ x := by linarith only [const]
  have log : (logK k:ℝ) ≤ x := g.log_le.val
  have plus : 2 + 2 * (logK k : ℝ) ≤ 4 * x := by linarith
  calc
    _ ≤ 10^7 * (4*x)^5 := by gcongr
    _ = 10^7 * 4^5 * x^5 := by ring
    _ ≤ x * x^5 := mul_le_mul_of_nonneg_right const (by positivity)
    _ = x^6 := by ring
    _ ≤ x^100 := pow_le_pow_right₀ hx (by decide)
    _ = _ := by
      unfold x
      rw [← Real.rpow_mul_natCast g.kpos.le]
      congr 1
      unfold sl
      norm_num

theorem closing_rail (g : Large ξ k) :
    ∃ c₀ : ℝ, Ready ξ c₀ k ∧ Rail.Three (loss ξ) c₀ := by
  have pos : 0 < loss ξ := div_pos g.pos (by norm_num)
  exact ⟨_,⟨g,closing_coefficient g⟩,PolyRail.three_contacts.power pos (closing_depth g)⟩

end LargeTransversals.Upper.Poly

end

section

/-! # Closing at a variable exponent

The same maximal block is used for the short chains and the direct
triples. The constant and exponent in the ordered detour estimate are
both chosen for the present k, before fixing the graph and the table.
-/

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Physical Physical.CubeGain

theorem closing_of_large {ξ : ℝ} {k : ℕ} (g : Rate.Large ξ k) :
    CubeGain.Closing ξ k := by
  obtain ⟨c₀,q,rail⟩ := closing_rail g
  intro V _ _ G F D H W P J m s L b T r₀ Δ R A C x X e Z cov inside attached many
    d base dj cy order lo hi table
  have nc := (circumference_le_card G J).trans (card_le_univ _)
  obtain ⟨v,a⟩ := q.measure order (card_le_univ P) nc lo hi
  obtain ⟨budget,price⟩ := q.short table a
  have heavy := X.heavy_cube (cov W (Subset.refl _)) many budget rail d cy base
    (inside W (Subset.refl _)) dj (attached W (Subset.refl _) _) price
  obtain ⟨room,excess⟩ := q.triple_size table a
  have full := cov W (Subset.refl _)
  obtain ⟨gate,inj,mem,⟨cables⟩⟩ := X.long_cables full many
    (q.width a) (q.degree table a) room heavy (q.dirty table a)
  obtain ⟨back⟩ := attached W (Subset.refl _) _ gate inj mem (by
    intro y _
    suffices #{z : Fin (triples ξ k) × Fin 3 | gate z.1 z.2 ∈ ({y} : Finset V)} ≤ 1
      from this.trans (by decide)
    apply card_le_one.mpr
    intro i hi j hj
    exact inj ((mem_singleton.mp (mem_filter.mp hi).2).trans
      (mem_singleton.mp (mem_filter.mp hj).2).symm))
  exact excess.not_ge (cables.bound back rail d cy base dj full.block
    (inside W (Subset.refl _)) full.away)

end LargeTransversals.Upper.Poly

end

section

noncomputable section

/-!
# Size of the separator with a variable exponent

Keep the loss from counting first arrivals as a power of the binary
logarithm. The remaining estimate is uniform in the length of the
missed cycle and in the number of prescribed contacts.
-/

namespace LargeTransversals.Upper.Poly
open Filter Real Search

private theorem separate_blocks {k n q d : ℕ} {ξ : ℝ} (small : ξ ≤ 1/1000)
    (hk : 1000000000 ≤ k) (hn : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (hq : q ≤ k)
    (hd : k ≤ 1000000*d) :
    ((q + 1 + n / (d / 1000) : ℕ) : ℝ) ≤ 2000000002 * (k:ℝ)^(2-ξ) := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp := zero_lt_one.trans_le one
  have many : (k:ℝ) ≤ (k:ℝ)^(2-ξ) :=
    (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le one (by linarith))
  have ds : k ≤ 2000000000*(d/1000) := by omega
  have div : (n / (d/1000) : ℕ) * k ≤ 2000000000*n := by
    calc
      _ ≤ (n / (d/1000)) * (2000000000*(d/1000)) := Nat.mul_le_mul_left _ ds
      _ = 2000000000*((n / (d/1000)) * (d/1000)) := by rw [Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have term : ((n / (d/1000) : ℕ) : ℝ) ≤ 2000000000*(k:ℝ)^(2-ξ) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 2000000000*(n:ℝ) := by exact_mod_cast div
      _ ≤ 2000000000*(k:ℝ)^(3-ξ) := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ = _ := by
        rw [show 3-ξ=2-ξ+1 by ring,rpow_add hp,rpow_one,mul_assoc]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [(Nat.cast_le.mpr hq : (q:ℝ) ≤ k),one,many,term]

/-- An explicit logarithmic allowance suffices for all separator inputs. -/
theorem quota_of_log {ξ : ℝ} {k : ℕ}
    (pos : 0 < ξ) (small : ξ ≤ 1/1000) (hk : 1000000000 ≤ k)
    (scale : ∀ l ≤ 4*logK k, Form.factor l 1 ≤ logK k ^ Form.exponent)
    (absorb : 3072000003072 * (logK k:ℝ)^(Form.exponent+1) ≤ (k:ℝ)^(ξ/2)) :
    Cube.Quota ξ k := by
  intro n q d hn hq hd
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have cube : n ≤ k^3 := by
    have upper : (n:ℝ) ≤ (k:ℝ)^3 :=
      hn.trans ((rpow_le_rpow_of_exponent_le one
        (show 3-ξ ≤ (3:ℝ) by linarith)).trans_eq (by norm_num))
    exact_mod_cast upper
  have depth := PickScale.log_le cube
  have growth := scale (Nat.log 2 n + 1) (by omega)
  have lg : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * (logK k:ℝ) := by exact_mod_cast depth
  have fac : ((Form.factor (Nat.log 2 n + 1) 1 + 1 : ℕ) : ℝ) ≤
      2 * (logK k:ℝ)^Form.exponent := by
    have unit : 1 ≤ logK k ^ Form.exponent := Nat.pow_pos (Nat.succ_pos _)
    exact_mod_cast (show Form.factor (Nat.log 2 n + 1) 1 + 1 ≤ 2*logK k^Form.exponent by omega)
  unfold CubeSeparate.limit
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 256*(2000000002 * (k:ℝ)^(2-ξ)) * (2 * (logK k:ℝ)^Form.exponent) *
        (3 * (logK k:ℝ)) := by
      have b := separate_blocks small hk hn hq hd
      gcongr
    _ = (k:ℝ)^(2-ξ) * (3072000003072 * (logK k:ℝ)^(Form.exponent+1)) := by
      rw [pow_succ]
      ring
    _ ≤ (k:ℝ)^(2-ξ) * (k:ℝ)^(ξ/2) :=
      mul_le_mul_of_nonneg_left absorb (by positivity)
    _ = (k:ℝ)^(2-ξ/2) := by
      rw [← rpow_add (zero_lt_one.trans_le one)]
      congr 1
      ring

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# The separator at the variable scale

One extra logarithm absorbs the absolute coefficient in the separator
bound. The factor from the first-arrival count is included in D.
-/

namespace LargeTransversals.Upper.Poly
open Filter Real Search

private theorem room_of_le {a b : ℕ} (h : 10^6 * (a + 1) ≤ b) : a + 1 + 1 ≤ b := by omega

theorem eventually_quota : ∀ᶠ k : ℕ in atTop, Cube.Quota (slack k) k := by
  filter_upwards [eventually_ge_atTop (1000000000:ℕ), Form.eventually 1,
    ArmNumbers.eventually_logK_ge 3072000003072,
    ArmNumbers.eventually_logK_pow (10^11 * D)] with k hk scale hl room
  have base : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have logbig : (1:ℝ) < logK k := by exact_mod_cast (show 1 < logK k by omega)
  have pos := log_pos base
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by have := D_ge; omega)
  have sp : 0 < slack k := by
    have := log_pos logbig
    unfold slack
    positivity
  have small : slack k ≤ 1/1000 := by
    have hreal : (logK k:ℝ)^(10^11 * D) ≤ k := by exact_mod_cast room
    have cost := log_le_log (pow_pos (zero_lt_one.trans logbig) _) hreal
    rw [log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cost
    rw [slack,div_le_iff₀ pos]
    linarith only [cost]
  refine quota_of_log sp small hk (fun l h => (scale l h).1) ?_
  have step := room_of_le D_room
  have power : (k:ℝ)^(η (slack k)) = (logK k:ℝ)^D := by
    rw [← rpow_natCast,rpow_def_of_pos (zero_lt_one.trans base),
      rpow_def_of_pos (zero_lt_one.trans logbig),η,slack]
    congr 1
    field_simp
  calc
    _ ≤ (logK k:ℝ) * (logK k:ℝ)^(Form.exponent+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ ≤ (logK k:ℝ)^D := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ logbig.le step
    _ ≤ (k:ℝ)^(slack k/2) := by
      rw [← power]
      apply rpow_le_rpow_of_exponent_le base.le
      unfold η
      linarith only [sp]

end LargeTransversals.Upper.Poly

end

end

section

namespace LargeTransversals.Upper.Poly
open Filter Search Physical

private theorem room {a : ℕ} (ha : 10^6 ≤ a) :
    (1:ℝ) < 1/100 * (a:ℝ) := by
  have h : (10:ℝ)^6 ≤ a := by exact_mod_cast ha
  linarith

theorem eventually_rate : ∀ᶠ k : ℕ in atTop, Rate.Large (slack k) k := by
  have hi := room D_ge
  filter_upwards [eventually_regular,tendsto_logK.eventually_ge_atTop (10^6),
    log_absorb (1/100) 3 1 (by rw [Nat.cast_one]; exact hi),
    log_absorb (1/100) (10^40) 0 (by rw [Nat.cast_zero]; exact zero_lt_one.trans hi)]
    with k r low hl hc
  rw [pow_one,show 1/100 * η (slack k) = Rate.sl (slack k) from by unfold Rate.sl; ring] at hl
  rw [pow_zero,mul_one,show 1/100 * η (slack k) = Rate.sl (slack k) from
    by unfold Rate.sl; ring] at hc
  refine ⟨r.pos,r.small,by exact_mod_cast (show 1 < k from r.big),?_,hc,low⟩
  intro n size
  exact le_trans (by exact_mod_cast PickScale.log_le size) hl

theorem endgame : Endgame.{0} := by
  filter_upwards [eventually_rate,eventually_quota,eventually_ge_atTop (10^10 : ℕ)]
    with k g quota big
  intro V _ _ G F C X gl m s R lev
  exact Cube.exit_lemma g gl lev (closing_of_large g) quota big

end LargeTransversals.Upper.Poly

end
