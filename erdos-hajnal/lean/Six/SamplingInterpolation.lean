module

public import Six.SamplingGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Passing from integral powers of an arbitrary large base to all large orders.
The hereditary exclusions are kept throughout, and constants independent of
the base can be absorbed in the exponent gap. -/

namespace Six
open SimpleGraph Filter

public theorem sample_bracket (a E L M : ℕ) (ha : 0 < a) (hE : 0 < E) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ r ≥ M, L ∣ r ∧ n ≤ (r^E)^a ∧
      ∃ p ≥ M, 2 ≤ p ∧ (p^E)^a ≤ n ∧ r ≤ 2*p := by
  let u := fun j : ℕ => L*(M+2+j)
  have uge (j : ℕ) : M+2+j ≤ u j := Nat.le_mul_of_pos_left _ hL
  have ul (j : ℕ) : L ≤ u j := Nat.le_mul_of_pos_right _ (by omega)
  refine eventually_atTop.mpr ⟨(u 0 ^ E)^a + 1, ?_⟩
  intro n hn
  have hex : ∃ j : ℕ, n ≤ (u j ^ E)^a := by
    have hu := uge n
    exact ⟨n,(show n ≤ u n by omega).trans
      ((Nat.le_self_pow hE.ne' _).trans (Nat.le_self_pow ha.ne' _))⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have hmin := Nat.find_spec hex
    rw [h] at hmin
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hu := Nat.find_spec hex
  rw [hj] at hu
  have hl := Nat.find_min hex (show j < Nat.find hex by omega)
  have hstep : u j.succ = u j + L := by simp only [u,Nat.succ_eq_add_one]; ring
  have hm := uge j
  have hm' := uge j.succ
  have hstep' := ul j
  exact ⟨u j.succ,by omega,Nat.dvd_mul_right _ _,hu,u j,by omega,by omega,
    (lt_of_not_ge hl).le,by omega⟩

public theorem sample_power {a b E K p r n : ℕ} {ε : ℝ} (hb : 0 < b) (hE : 0 < E)
    (he : 0 < ε) (gap : (b : ℝ) < ε * a / 2)
    (hp : 2 ≤ p) (hK : 2*K ≤ p) (hr : r ≤ 2*p) (hn : (p^E)^a ≤ n) :
    ((K*(r^E)^b : ℕ) : ℝ) < (n : ℝ)^ε := by
  have hs : K*r ≤ p^2 := by
    calc
      _ ≤ K*(2*p) := Nat.mul_le_mul_left _ hr
      _ = 2*K*p := by ring
      _ ≤ p*p := Nat.mul_le_mul_right _ hK
      _ = p^2 := (sq p).symm
  have hbound : K*(r^E)^b ≤ (p^E)^(2*b) := by
    calc
      _ ≤ K^(E*b) * (r^E)^b :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.mul_pos hE hb).ne' _)
      _ = (K*r)^(E*b) := by rw [← pow_mul,mul_pow]
      _ ≤ (p^2)^(E*b) := Nat.pow_le_pow_left hs _
      _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring
  have hm : (1 : ℝ) < (p^E : ℕ) := by
    exact_mod_cast (Nat.one_lt_pow hE.ne' (show 1 < p from hp))
  have hbig : ((2*b : ℕ) : ℝ) < (a : ℝ)*ε := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (a : ℝ)]
    linarith
  apply lt_of_le_of_lt (Nat.cast_le.mpr hbound)
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) he.le)
  rw [Nat.cast_pow (p^E) (2*b),Nat.cast_pow (p^E) a,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _),← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hm hbig

public section
variable {Forbid : ∀ {U : Type}, SimpleGraph U → Prop}

/-- The base may be restricted to multiples of a fixed positive integer L. -/
theorem interpolate_scaled (a b E K L : ℕ) (ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hL : 0 < L)
    (he : 0 < ε) (gap : (b : ℝ) < ε * a / 2)
    (hex : ∀ᶠ r : ℕ in atTop, L ∣ r →
      ∃ G : SimpleGraph (Fin ((r^E)^a)),
        (∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g G)) ∧
        G.indepNum ≤ K*(r^E)^b ∧ G.cliqueNum ≤ K*(r^E)^b) :
    ∀ᶠ n : ℕ in atTop, ∃ H : SimpleGraph (Fin n),
      (∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g H)) ∧
      (H.indepNum : ℝ) < (n : ℝ)^ε ∧ (H.cliqueNum : ℝ) < (n : ℝ)^ε := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp hex
  refine (sample_bracket a E L (max R (2*K)) ha hE hL).mono ?_
  rintro n ⟨r,hr,hdvd,hn,p,hp,h2,hlo,hstep⟩
  obtain ⟨G,hno,hi,hc⟩ := hR r ((le_max_left ..).trans hr) hdvd
  have hu := sample_power hb hE he gap h2 ((le_max_right ..).trans hp) hstep hlo
  let e := Fin.castLEEmb hn
  refine ⟨G.comap e,fun F hf => ⟨fun f => (hno F hf).false
    ((SimpleGraph.Embedding.comap e G).comp f)⟩,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.cast_le.mpr ((sample_pullback_indep e G).trans hi)) hu
  · exact lt_of_le_of_lt (Nat.cast_le.mpr ((sample_pullback_clique e G).trans hc)) hu

/-- Concrete form for the degree exponent 3h and a fixed bound K. -/
theorem interpolate_samples (a h E K : ℕ) (ε : ℝ) (ha : 0 < a) (hE : 0 < E)
    (he : 0 < ε) (gap : ((3*h+2 : ℕ) : ℝ) < ε*a/2)
    (hex : ∀ᶠ r : ℕ in atTop,
      ∃ G : SimpleGraph (Fin ((r^E)^a)),
        (∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g G)) ∧
        G.indepNum ≤ K ∧ G.cliqueNum < (r^E)^(3*h+2)) :
    ∀ᶠ n : ℕ in atTop, ∃ H : SimpleGraph (Fin n),
      (∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g H)) ∧
      (H.indepNum : ℝ) < (n : ℝ)^ε ∧ (H.cliqueNum : ℝ) < (n : ℝ)^ε := by
  apply interpolate_scaled (Forbid := @Forbid) a (3*h+2) E (K+1) 1 ε
    ha (by omega) hE (by decide) he gap
  refine (hex.and (eventually_ge_atTop 1)).mono ?_
  rintro r ⟨⟨G,hno,hi,hc⟩,hr⟩ _
  exact ⟨G,hno,hi.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (Nat.pow_pos hr)))),hc.le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

end
end Six
