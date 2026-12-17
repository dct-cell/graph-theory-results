module

public import LPTLCT.Upper.Rail.Excursions
public import LPTLCT.Upper.Rail.DetoursLog
public import LPTLCT.Upper.Rail.MatchingLog

@[expose] public section

section

/-!
# Polylogarithmic losses for prescribed-end paths on ordered rails

No result on routes in an expanding graph is needed. The construction
uses colored incidence graphs and the prefix parity test.
-/
namespace PolyRail

theorem two_rails : MatchingGoal := matching_of_many manyPattern

theorem three_contacts : ThreeGoal := three_of_many manyPattern

end PolyRail

end

section

/-!
# Power-loss versions of the finite rail estimates

The two-rail conclusion below allows arbitrary endpoints. The stronger
finite version in PolyRail keeps both ends of the first path.
-/

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical Sym2

theorem three (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ Three ε c :=
  PolyRail.ThreeGoal.asymptotic PolyRail.three_contacts ε hε

private theorem poly_scale (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∃ L : ℕ, 1 ≤ L ∧ m ≤ 2^L ∧
      (10^7 : ℝ)*(L:ℝ)^4 ≤ (m:ℝ)^ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (8/ε)
  have ratio := (div_lt_iff₀ pos).mp hb
  let D : ℝ := 10^7 * (1 + 2*(b:ℝ))^4
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (D^((ε/2)⁻¹))
  refine ⟨N+2,by omega,?_⟩
  intro m big
  have base : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let z := (m:ℝ)^(ε/8)
  have hz : 1 ≤ z := Real.one_le_rpow base (by positivity)
  let t := ⌈z⌉₊
  have width : m ≤ t^b := by
    have h : (m : ℝ) ≤ (t : ℝ)^b := by
      calc
        _ = (m : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (m : ℝ)^(ε / 8 * (b : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le base (by linarith)
        _ = z^b := Real.rpow_mul_natCast (by positivity) _ _
        _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hz) (Nat.le_ceil z) b
    exact_mod_cast h
  let L := 1 + b*t
  refine ⟨L,by unfold L; omega,?_,?_⟩
  · calc
      _ ≤ (2^t)^b := width.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ 2^L := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide)
                        (by unfold L; rw [Nat.mul_comm t]; omega)
  · have tbound : (t : ℝ) ≤ 2*z := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans hz)
      unfold t
      linarith
    have depth : (L : ℝ) ≤ (1+2*(b:ℝ))*z := by
      unfold L
      push_cast
      linarith [mul_le_mul_of_nonneg_left tbound (Nat.cast_nonneg (α:=ℝ) b)]
    have power : z^4 = (m:ℝ)^(ε/2) := by
      unfold z
      rw [←Real.rpow_mul_natCast (by positivity)]
      congr 1
      norm_num
      ring
    have coeff : D ≤ (m:ℝ)^(ε/2) := by
      have est := Real.rpow_le_rpow (by positivity : 0 ≤ D^((ε/2)⁻¹))
        (hN.le.trans (Nat.cast_le.mpr (show N ≤ m by omega))) (by positivity : 0 ≤ ε/2)
      rw [Real.rpow_inv_rpow hD.le (by positivity)] at est
      exact est
    calc
      _ ≤ (10:ℝ)^7*((1+2*(b:ℝ))*z)^4 := by gcongr
      _ = D * (m:ℝ)^(ε/2) := by rw [mul_pow,power]; unfold D; ring
      _ ≤ (m:ℝ)^(ε/2)*(m:ℝ)^(ε/2) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by rw [←Real.rpow_add (by positivity),add_halves]

/-- Uniform threshold for all finite graphs with two disjoint rails
and a matching of sufficiently many edges between them. -/
theorem bcps (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {a b d e : V} {P : G.Walk a b} {Q : G.Walk d e}
    {l r : I → V}, N ≤ Fintype.card I → P.IsPath → Q.IsPath →
    Disjoint P.support.toFinset Q.support.toFinset →
    (∀ i, l i ∈ P.support) → (∀ i, r i ∈ Q.support) →
    Function.Injective l → Function.Injective r → (∀ i, G.Adj (l i) (r i)) →
    ∃ (x y : V) (p : G.Walk x y) (T : Finset I), p.IsPath ∧
      p.support.toFinset ⊆ P.support.toFinset ∪ Q.support.toFinset ∧
      (∀ u v, s(u,v) ∈ p.edges →
        s(u,v) ∈ P.edges ∨ s(u,v) ∈ Q.edges ∨ ∃ i ∈ T, s(l i,r i) = s(u,v)) ∧
      (∀ i ∈ T, s(l i,r i) ∈ p.edges) ∧ (Fintype.card I : ℝ)^(1-ε) ≤ T.card := by
  obtain ⟨N,two,lim⟩ := poly_scale ε hε
  refine ⟨N,?_⟩
  intro V I _ _ _ _ G a b d e P Q l r big hp hq dis hl hr il ir link
  obtain ⟨L,one,scale,loss⟩ := lim _ big
  obtain ⟨p,T,path,sub,uses,hits,count⟩ := PolyRail.two_rails (two.trans big)
    one scale hp hq dis hl hr il ir link
  refine ⟨a,b,p,T,path,sub,uses,hits,?_⟩
  have positive : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos positive ε)
  rw [←Real.rpow_add positive,show ε+(1-ε)=1 by ring,Real.rpow_one]
  exact (show (Fintype.card I : ℝ) ≤ 10^7*(L:ℝ)^4*T.card by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg _))

/-- The power form of the end-to-end detour lemma. -/
theorem three_contacts (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V I : Type} [Fintype V] [DecidableEq V]
      [Fintype I] [DecidableEq I] [Nonempty I] {G : SimpleGraph V}
      {x y : V} {P : G.Walk x y} {w : ℕ}, P.IsPath →
      ∀ D : Detours P I 3 w, ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
        c * w * (Fintype.card I : ℝ)^(1-ε) ≤ Q.length := by
  obtain ⟨c,hc,route⟩ := three ε hε
  refine ⟨c,hc,?_⟩
  intro V I _ _ _ _ _ G x y P w hp D
  obtain ⟨Q,hq,sub,bound⟩ := route hp le_rfl D
  refine ⟨Q,hq,sub,?_⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos pos ε)
  rw [mul_left_comm,← Real.rpow_add pos,show ε+(1-ε)=1 by ring,Real.rpow_one]
  exact bound

end LargeTransversals.Upper.Rail

end
