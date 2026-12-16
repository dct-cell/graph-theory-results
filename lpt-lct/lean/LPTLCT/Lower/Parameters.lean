module

public import LPTLCT.Lower.Main
public import LPTLCT.Upper.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
# Passage to real logarithms

The finite theorems use integer exponents and floors. The estimates below
give the growth statements with the ordinary natural logarithm, including
the leading constants in the minimum-degree and girth bounds.
-/

open Size Real Filter

/-- One choice of the absolute constant works at all orders and for every
connectivity. The examples in this statement retain the extremal structure
and all three ground sets of the full theorem. -/
theorem lower_bounds_full :
    ∃ C₀ C : ℕ, C = 24*C₀+43 ∧ C₀ = 10^12 ∧
      ∀ r k n : ℕ, 1 ≤ r → 1 ≤ k →
      let N := (r+1)^(C*r^2*k)
      (N ≤ n → ∃ d, n ≤ N*d ∧ Example C₀ n r k d 0) ∧
      (∀ d h, max 3 r ≤ d → 4 ≤ h → h % 2 = 0 →
        N*(d-1)^(h-3) ≤ n → Example C₀ n r k d h) ∧
      (∀ g, 1 ≤ g → (r+1)^(C*r^2*k+g) ≤ n → Example C₀ n r k (max 3 r) g) := by
  refine ⟨10^12,_,rfl,rfl,?_⟩
  intro r k n hr hk
  exact ⟨Lower.dense_bound (C₀:=10^12) le_rfl r k n hr hk,
    fun d h => Lower.girth_bound (C₀:=10^12) le_rfl r k n d h hr hk,
    fun g => Lower.forEveryGirth (C₀:=10^12) le_rfl r k g n hr hk⟩

namespace Lower

lemma coefficient {ε : ℝ} (e : 0 < ε) :
    ∃ B : ℕ, 2 ≤ B ∧ 1 ≤ (B:ℝ)*ε := by
  obtain ⟨b,hb⟩ := exists_nat_ge (1/ε)
  exact ⟨max b 2,le_max_right _ _,(div_le_iff₀ e).mp
    (hb.trans (by exact_mod_cast le_max_left b 2))⟩

lemma exponent_le {ε : ℝ} {B : ℕ} (hb : 2 ≤ B) (e : 1 ≤ (B:ℝ)*ε) :
    1-ε ≤ (B-1:ℕ)/(B:ℝ) := by
  have pos : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
  rw [le_div_iff₀ pos,Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one]
  linarith

lemma dense_power {ε : ℝ} {B n d : ℕ} (hb : 2 ≤ B) (e : 1 ≤ (B:ℝ)*ε)
    (hn : 1 ≤ n) (h : n^(B-1) ≤ d^B) : (n:ℝ)^(1-ε) ≤ d := by
  have nd : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
  calc
    _ ≤ (n:ℝ)^((↑(B-1:ℕ):ℝ)/B) := rpow_le_rpow_of_exponent_le nd (exponent_le hb e)
    _ = ((n:ℝ)^(B-1))^(1/(B:ℝ)) := by
      rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ n),mul_one_div]
    _ ≤ ((d:ℝ)^B)^(1/(B:ℝ)) :=
      rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
    _ = _ := by
      rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ d),mul_one_div,div_self pos.ne',rpow_one]

lemma girth_log {ε : ℝ} {B n q g : ℕ} (hb : 2 ≤ B) (e : 1 ≤ (B:ℝ)*ε)
    (hn : 1 ≤ n) (hq : 2 ≤ q) (h : n^(B-1) < q^(g*B)) :
    (1-ε)*Real.logb q n ≤ g := by
  have bpos : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
  have qpos : (1:ℝ) < q := by exact_mod_cast hq
  have npos : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ineq : (n:ℝ)^(B-1) < (q:ℝ)^(g*B) := by exact_mod_cast h
  have lt := Real.log_lt_log (by positivity) ineq
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul] at lt
  have main := mul_le_mul_of_nonneg_right (exponent_le hb e) (Real.log_nonneg npos)
  rw [Real.logb,←mul_div_assoc,div_le_iff₀ (Real.log_pos qpos)]
  apply main.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ bpos]
  linarith

lemma realCount {r n t k : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (count : k = Nat.log (r+1) n / t) (hn : 1 ≤ n) :
    (1 / (2 * t * Real.log (r+1:ℝ))) * Real.log n ≤ k := by
  have base : 1 < r+1 := by omega
  have bpos : (1:ℝ) < r+1 := by exact_mod_cast base
  have lpos := Real.log_pos bpos
  have tpos : (0:ℝ)<t := by exact_mod_cast ht
  have number : Nat.log (r+1) n < (k+1)*t := by
    rw [count,Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have more : n < (r+1)^(2*k*t) := Nat.lt_pow_of_log_lt base
    (number.trans_le (Nat.mul_le_mul_right _ (by omega)))
  have top : (n:ℝ) < (r+1:ℝ)^(2*k*t) := by exact_mod_cast more
  have small := Real.log_lt_log (by positivity) top
  rw [Real.log_pow] at small
  push_cast at small
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith

/-- For ε > 0 and fixed r, two graphs of each sufficiently large order
attain the same prescribed transversal number. -/
theorem fixed_r {C₀ r : ℕ} (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k d g : ℕ, 1 ≤ k ∧
      c*Real.log n ≤ k ∧ (n:ℝ)^(1-ε) ≤ d ∧
      (1-ε)*Real.logb (↑(max 3 r - 1 : ℕ)) n ≤ g ∧
      Example C₀ n r k d 0 ∧ Example C₀ n r k (max 3 r) g := by
  obtain ⟨B,hb,hε⟩ := coefficient he
  let t := (24*C₀+43)*r^2*B
  have ht : 1 ≤ t := Nat.succ_le_of_lt (by unfold t; positivity)
  have lpos := Real.log_pos (by exact_mod_cast (show 1 < r+1 by omega) : (1:ℝ) < r+1)
  refine ⟨1/(2*t*Real.log (r+1:ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((r+1)^t),eventually_ge_atTop 1] with n size hn
  obtain ⟨hk,⟨d,degree,G⟩,⟨g,girth,H⟩⟩ := abstract_bounds big r B n hr hb size
  exact ⟨_,d,g,hk,realCount hr ht hk rfl hn,dense_power hb hε hn degree,
    girth_log hb hε hn (by omega) girth,G,H⟩

end Lower
end LargeTransversals

end

section

namespace LargeTransversals.Lower
open Finset SimpleGraph
open scoped Sym2

/-!
## Connectivity and the transversal number growing together

The parameter is rounded only once, after taking the real cube root.
-/
open Real Filter Size

noncomputable section

def diagonal (c : ℝ) (n : ℕ) : ℕ :=
  ⌊c*(Real.log n / Real.log (Real.log n))^(1/3:ℝ)⌋₊

private lemma ratio_large {c : ℝ} (pos : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧
      1 ≤ c * (x / Real.log x) ^ (1/3:ℝ) := by
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).def
    (by positivity : (0:ℝ) < c^3)
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tiny] with x hx high small
  refine ⟨high,?_⟩
  change ‖Real.log x‖ ≤ c^3 * ‖x^(1:ℝ)‖ at small
  rw [rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log x),
    abs_of_nonneg (by linarith : 0 ≤ x)] at small
  have rise : (1/c)^3 ≤ x/Real.log x := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by linarith)]
    linarith only [small]
  calc
    (1:ℝ) = c * (((1/c)^3)^(1/3:ℝ)) := by
      rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ 1/c)]
      norm_num
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) rise (by norm_num)) pos.le

private lemma budget {n k : ℕ} {c : ℝ} (pos : 0 < c)
    (high : 1 ≤ Real.log (Real.log n)) (size : 1 ≤ Real.log n) (value : k = diagonal c n) :
    (k:ℝ)^3 * Real.log (Real.log n) ≤ c^3 * Real.log n := by
  have hx : 0 ≤ Real.log n := by linarith
  have hh : 0 < Real.log (Real.log n) := by linarith
  have top : (k:ℝ) ≤ c * (Real.log n/Real.log (Real.log n))^(1/3:ℝ) := by
    rw [value]
    exact Nat.floor_le (by positivity)
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg _) top 3
  have id : ((Real.log n/Real.log (Real.log n))^(1/3:ℝ))^3 =
      Real.log n/Real.log (Real.log n) := by
    rw [← rpow_mul_natCast (by positivity : (0:ℝ) ≤ Real.log n/Real.log (Real.log n))]
    norm_num
  rw [mul_pow,id,← mul_div_assoc] at cube
  exact (le_div_iff₀ hh).mp cube

lemma threshold {n k C : ℕ} {c : ℝ} (pos : 0 < c) (cp : 1 ≤ C)
    (low : 1 ≤ k) (size : 1 ≤ Real.log n) (more : 1 ≤ Real.log (Real.log n))
    (small : ((C:ℝ)+1)*c^3 ≤ 1) (value : k = diagonal c n) :
    (k+1)^((C+1)*k^3) ≤ n ∧
      (((k+1)^(C*k^3) : ℕ):ℝ) ≤ (n:ℝ)^((C:ℝ)*c^3) := by
  have ip : (1:ℝ) ≤ k := by exact_mod_cast low
  have high : (1:ℝ) ≤ C := by exact_mod_cast cp
  have np : 0 < (n:ℝ) := by
    by_contra! no
    have := le_antisymm no (Nat.cast_nonneg n)
    rw [this,Real.log_zero] at size
    norm_num at size
  have cube := budget pos more size value
  have total : ((C:ℝ)+1)*((k:ℝ)^3*Real.log (Real.log n)) ≤ Real.log n := by
    refine (mul_le_mul_of_nonneg_left cube (by positivity : (0:ℝ) ≤ C+1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by linarith) small
  have reach : (k:ℝ)+1 ≤ Real.log n := by
    have k₃ : (k:ℝ) ≤ (k:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ ip (by decide : 1 ≤ (3:ℕ))
    have e : (k:ℝ) ≤ (k:ℝ)^3*Real.log (Real.log n) :=
      k₃.trans (le_mul_of_one_le_right (by positivity) more)
    linarith only [total,ip,e,mul_le_mul_of_nonneg_right high
      (le_trans (by positivity : 0 ≤ (k:ℝ)) e)]
  have compare := Real.log_le_log (by positivity) reach
  have original := mul_le_mul_of_nonneg_left compare (by positivity : (0:ℝ) ≤ (k:ℝ)^3)
  constructor
  · have goal : ((k:ℝ)+1)^((C+1)*k^3) ≤ (n:ℝ) := by
      apply (Real.log_le_log_iff (by positivity) np).mp
      rw [Real.log_pow]
      push_cast
      linarith only [total,mul_le_mul_of_nonneg_left original (by positivity : (0:ℝ) ≤ C+1)]
    exact_mod_cast goal
  push_cast
  apply (Real.log_le_log_iff (by positivity) (rpow_pos_of_pos np _)).mp
  rw [Real.log_pow,Real.log_rpow np]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (original.trans cube) (Nat.cast_nonneg C : (0:ℝ) ≤ C)]

/-- The high-degree witness and the high-girth witness have the same
connectivity k and both have transversal number exactly k+1. -/
theorem simultaneous {C₀ : ℕ} (big : 10^12 ≤ C₀) :
    let C := 24*C₀+43
    ∀ c : ℝ, 0 < c → ((C:ℝ)+1)*c^3 ≤ 1 →
      ∀ᶠ n : ℕ in atTop, let k := diagonal c n
      1 ≤ k ∧ (∃ d : ℕ, (n:ℝ)^(1-(C:ℝ)*c^3) ≤ d ∧ Example C₀ n k k d 0) ∧
        Example C₀ n k k (max 3 k) k := by
  intro C c pos small
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually_ge_atTop 1,t.eventually (ratio_large pos),
    eventually_ge_atTop 1] with n size higher hn
  let k := diagonal c n
  have hk : 1 ≤ k := (Nat.le_floor (by simpa using higher.2))
  obtain ⟨mass,saving⟩ := threshold (C:=C) pos (by unfold C; omega)
    hk size higher.1 small (show k = diagonal c n by rfl)
  obtain ⟨⟨d,h,graph⟩,other⟩ := growing big k n hk mass
  refine ⟨hk,⟨d,?_,graph⟩,other⟩
  have deg : (n:ℝ) ≤ (((k+1)^(C*k^3) : ℕ):ℝ) * d := by
    unfold Size.base at h
    rw [show (24*C₀+43)*k^2*k = C*k^3 by unfold C; ring] at h
    exact_mod_cast h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [rpow_sub np,rpow_one,div_le_iff₀ (rpow_pos_of_pos np _),mul_comm]
  exact deg.trans (mul_le_mul_of_nonneg_right saving (Nat.cast_nonneg _))

end

end LargeTransversals.Lower

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
# Statements using graph parameters

Here lpt and lct take the minimum over the supports of actual simple
paths and cycles in a finite graph. The union in joint includes both
families, irrespective of their different maximum orders. We relate
the construction to Mathlib's bipartiteness, minimum degree and girth.
-/
open Upper Pairs
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def lpt (G : SimpleGraph V) := τ (Route.family Route.verts (Route.Path G))
def lct (G : SimpleGraph V) := τ (Route.family Route.verts (Route.Cycle G))
def joint (G : SimpleGraph V) :=
  τ (Route.family Route.verts (Route.Path G) ∪ Route.family Route.verts (Route.Cycle G))

theorem minimum_eq {t : ℕ} {F : Set (Finset V)} {X : Finset V}
    (minX : Minimum 1 t F X) : τ F = t := by
  have clear : ∅ ∉ F := by
    intro e
    have := minX.1 _ e
    simp at this
  obtain ⟨S,hit,size,_⟩ := τ_minimum clear
  exact le_antisymm ((τ_le minX.1).trans_eq minX.2.1) ((minX.2.2 S hit).trans_eq size)

theorem CommonMinimum.values {t : ℕ} (h : CommonMinimum G t) :
    lpt G = t ∧ lct G = t ∧ joint G = t := by
  obtain ⟨S,hp,hc,hb⟩ := h
  exact ⟨minimum_eq hp,minimum_eq hc,minimum_eq hb⟩

omit [Fintype V] [DecidableEq V] in
lemma Girth.TwoColors.bipartite {c : V → Bool} (color : Girth.TwoColors G c) :
    G.IsBipartite := by
  let f : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  exact ⟨Coloring.mk (fun x => f (c x)) (fun {_ _} e => f.injective.ne (color _ _ e))⟩

lemma lct_positive (pos : 0 < lct G) : ¬G.IsAcyclic := by
  intro ac
  have empty : Route.family Route.verts (Route.Cycle G) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro T ⟨Q,hQ,_⟩
    obtain ⟨_,w,cy,_⟩ := hQ.1
    exact ac _ cy
  rw [lct,empty,τ_empty] at pos
  omega

omit [Fintype V] [DecidableEq V] in
lemma Connectivity.Exactly.connected {r : ℕ} (conn : Connectivity.Exactly G r) (hr : 1 ≤ r) :
    G.Connected := by
  have base := conn.1 ∅ (by simp; omega)
  let lift (x : V) : {v : V // v ∉ (∅ : Finset V)} := ⟨x,by simp⟩
  obtain ⟨x⟩ := base.nonempty
  refine @SimpleGraph.Connected.mk _ G ?_ ⟨x.val⟩
  intro i j
  exact Connectivity.along (H:=Connectivity.rest G ∅) Subtype.val
    (fun a b e => (show G.Adj a.val b.val from e).reachable)
    (base.preconnected (lift i) (lift j))

/-- Only graph properties and ordinary cardinalities occur in this
statement. The common minimum set itself is also supplied. -/
def Achieves {n : ℕ} (G : SimpleGraph (Fin n)) (r k d g : ℕ) : Prop :=
  G.IsBipartite ∧ G.Connected ∧ Connectivity.Exactly G r ∧ d ≤ G.minDegree ∧
  g ≤ G.girth ∧ lpt G = k+1 ∧ lct G = k+1 ∧ joint G = k+1 ∧ CommonMinimum G (k+1)

theorem Example.achieves {C₀ n r k d g : ℕ} (hr : 1 ≤ r)
    (h : Example C₀ n r k d g) : ∃ G : SimpleGraph (Fin n), Achieves G r k d g := by
  obtain ⟨G,⟨c,bip⟩,cut,deg,girth,minimum⟩ := h.forget
  obtain ⟨lp,lc,ju⟩ := minimum.values
  have conn := cut.connected hr
  have : NeZero n := by
    obtain ⟨x⟩ := conn.nonempty
    exact ⟨(Nat.zero_lt_of_lt x.isLt).ne'⟩
  obtain ⟨x,w,cy,eq⟩ := exists_girth_eq_length.mpr
    (lct_positive (G:=G) (by rw [lc]; omega))
  exact ⟨G,bip.bipartite,conn,cut,minDegree_of_hasDegree G deg,
    (girth _ w cy).trans_eq eq.symm,lp,lc,ju,minimum⟩

theorem prescribed_lower :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ r k n : ℕ, 1 ≤ r → 1 ≤ k →
      let N := (r+1)^(C*r^2*k)
      (N ≤ n → ∃ G : SimpleGraph (Fin n), n ≤ N*G.minDegree ∧
        Achieves G r k G.minDegree 0) ∧
      (∀ d h, max 3 r ≤ d → 4 ≤ h → h%2=0 → N*(d-1)^(h-3) ≤ n →
        ∃ G : SimpleGraph (Fin n), Achieves G r k d h) := by
  obtain ⟨_,C,eq,_,all⟩ := lower_bounds_full
  refine ⟨C,by omega,?_⟩
  intro r k n hr hk
  obtain ⟨den,hi,_⟩ := all r k n hr hk
  constructor
  · intro large
    obtain ⟨d,size,ex⟩ := den large
    obtain ⟨G,bp,con,cut,deg,rem⟩ := ex.achieves hr
    exact ⟨G,size.trans (Nat.mul_le_mul_left _ deg),bp,con,cut,le_rfl,rem⟩
  intro d h hd hh ev high
  exact (hi d h hd hh ev high).achieves hr

/-- Two on every one of the three ordinary transversal parameters,
at any prescribed positive connectivity. -/
theorem no_connectivity_threshold (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ G.Connected ∧ Connectivity.Exactly G r ∧
      lpt G = 2 ∧ lct G = 2 ∧ joint G = 2 ∧ NoCommonVertices G := by
  let t := 24*10^12+43
  refine ⟨Size.base t r 1,?_⟩
  intro n hn
  obtain ⟨_,_,ex⟩ := Lower.dense_bound (C₀:=10^12) le_rfl r 1 n hr (by decide) hn
  obtain ⟨G,⟨c,bip⟩,cut,_,_,no⟩ := ex.no_common
  obtain ⟨lp,lc,j⟩ := (show CommonMinimum G 2 from no.2).values
  exact ⟨G,bip.bipartite,cut.connected hr,cut,lp,lc,j,no⟩

end
end LargeTransversals

end
