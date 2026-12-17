module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Conclusion
public import LPTLCT.Upper.Rail.Theorems

@[expose] public section

section

/-!
# The initial connections at order below the cubic threshold

The integer budgets are unchanged. The detour estimate is used at a
positive exponent smaller than the slack in the order. This leaves
enough room for the sixty factors of the binary logarithm used in the
initial construction.
-/

namespace LargeTransversals.Upper.Cube

open Filter ArmNumbers SimpleGraph Finset

namespace Seed

variable {ξ δ c : ℝ} {k n L scale : ℕ}

/-- Every positive power eventually absorbs the entire logarithmic budget. -/
theorem log_budget (pos : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (Search.logK k : ℝ)^60 ≤ (k : ℝ)^δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (60 / δ)
  have room : (60:ℝ) ≤ (m:ℝ)*δ := ((div_lt_iff₀ pos).mp hm).le
  filter_upwards [eventually_logK_pow m, eventually_logK_ge 1] with k large base
  have hL : (1:ℝ) ≤ Search.logK k := by exact_mod_cast base
  calc
    _ = (Search.logK k : ℝ)^(60:ℝ) := by norm_num
    _ ≤ (Search.logK k : ℝ)^((m:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le hL room
    _ = ((Search.logK k : ℝ)^m)^δ := Real.rpow_natCast_mul (by positivity) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast large) pos.le

/-- The same comparison handles the volume estimates and the detour. -/
def Margin (k n L : ℕ) (δ : ℝ) : Prop :=
  (n:ℝ)*(L:ℝ)^60*(k:ℝ)^δ < (k:ℝ)^3

theorem eventually_margin (slack : δ < ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (k:ℝ)^(3-ξ) →
      Margin k n (Search.logK k) δ := by
  filter_upwards [eventually_gt_atTop (1:ℕ),log_budget (show 0 < (ξ-δ)/2 by linarith)]
    with k hk bound n order
  have big : (1:ℝ) < k := by exact_mod_cast hk
  have kp := zero_lt_one.trans big
  unfold Margin
  calc
    _ ≤ (k:ℝ)^(3-ξ)*(k:ℝ)^((ξ-δ)/2)*(k:ℝ)^δ := by gcongr
    _ = (k:ℝ)^(3-ξ+(ξ-δ)/2+δ) := by rw [← Real.rpow_add kp, ← Real.rpow_add kp]
    _ < (k:ℝ)^(3:ℝ) := Real.rpow_lt_rpow_of_exponent_lt big (by linarith)
    _ = _ := by norm_num

theorem Margin.order (bound : Margin k n L δ) (pos : 0 < δ) (hk : 1 ≤ k) :
    n * L^60 < k^3 := by
  have factor := Real.one_le_rpow (by exact_mod_cast hk : (1:ℝ) ≤ k) pos.le
  have small : (n:ℝ)*(L:ℝ)^60 < (k:ℝ)^3 :=
    (le_mul_of_one_le_right (by positivity) factor).trans_lt bound
  exact_mod_cast small

/-- A path with the length guaranteed by the detour theorem breaks the
circumference bound even after integer rounding of both factors. -/
theorem long (e : Enough k n L scale) (bound : Margin k n L δ)
    (pos : 0 < δ) (coef : 1 ≤ (L : ℝ)*c) (kn : k ≤ n)
    (l : ℕ) (gain : c * ((k/L^14:ℕ):ℝ) * (k/L^15:ℕ) ≤ ((k/L^15:ℕ):ℝ)^δ * l) :
    2 ≤ l ∧ 8*0 ≤ l ∧ 4*n < k*l := by
  have large : 4*n < k*l := by
    by_contra! le
    let p := k/L^14
    let t := k/L^15
    have kp : (k:ℝ) ≤ (L:ℝ)^15*(p:ℝ) := by
      exact_mod_cast e.factor (m := 14) (by decide)
    have kt : (k:ℝ) ≤ (L:ℝ)^16*(t:ℝ) := by
      exact_mod_cast e.factor (m := 15) (by decide)
    have size : (k:ℝ)*l ≤ 4*(n:ℝ) := by exact_mod_cast le
    have th : (t:ℝ)^δ ≤ (k:ℝ)^δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self k (L^15)) pos.le
    have ln : 4*L^32 ≤ L^60 :=
      (Nat.mul_le_mul_right _ (le_trans (by decide) e.many)).trans
        ((pow_succ' L 32).symm.le.trans (Nat.pow_le_pow_right e.pos (by decide)))
    have log : 4*(L:ℝ)^32 ≤ (L:ℝ)^60 := by exact_mod_cast ln
    change c*(p:ℝ)*t ≤ (t:ℝ)^δ*l at gain
    unfold Margin at bound
    apply bound.not_ge
    calc
      (k:ℝ)^3 = (k:ℝ)*((k:ℝ)*(k:ℝ))*1 := by ring
      _ ≤ (k:ℝ)*((L^15*(p:ℝ))*(L^16*(t:ℝ)))*((L:ℝ)*c) := by gcongr
      _ = (k:ℝ)*(L:ℝ)^32*(c*(p:ℝ)*t) := by ring
      _ ≤ (k:ℝ)*(L:ℝ)^32*((t:ℝ)^δ*l) := by gcongr
      _ = (k*l:ℝ)*(L:ℝ)^32*(t:ℝ)^δ := by ring
      _ ≤ 4*(n:ℝ)*(L:ℝ)^32*(k:ℝ)^δ := by gcongr
      _ = (n:ℝ)*(4*(L:ℝ)^32)*(k:ℝ)^δ := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_,Nat.zero_le _,large⟩
  by_contra! small
  have := Nat.mul_le_mul_left k (show l ≤ 1 by omega)
  omega

/-- Any fixed positive detour exponent below ξ works with the original
integer parameters. The threshold is uniform in the graph order. -/
theorem eventually_fits (pos : 0 < δ) (slack : δ < ξ)
    (depth : 8 ≤ scale) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → (n:ℝ) ≤ (k:ℝ)^(3-ξ) →
      ∃ (b : ArmParams) (t : ℕ), b.Fits k n 0 ∧ Search.Standard k scale b ∧
        FlowFits k n n 0 b.r b.p b.f t δ c := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_logK_ge 1000000,
    eventually_logK_ge (40*scale),eventually_logK_pow 60,eventually_coefficient hc,
    eventually_margin slack] with k hk many base room coeff size n kn order
  have bound := size n order
  have e : Enough k n (Search.logK k) scale :=
    ⟨many,depth,base,room,Nat.lt_pow_succ_log_self (by decide) k,bound.order pos hk⟩
  exact ⟨_,k / Search.logK k ^ 15,e.fits,standard _ _,
    e.supply (m := 15) (by decide),e.narrow,e.half,e.budget,e.p_volume,e.k_r,
    e.small_volume,long e bound pos coeff kn⟩

end Seed

/-- Reduction from the cubic order range to exclusion of the standard
search instance, using the ordered detours theorem at exponent ξ/100. -/
theorem no_small (rail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ Rail.Three ε c)
    (no : NoArms.{0}) (ξ : ℝ) (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)), τ F = k → Intersecting F →
      (∀ A ∈ F, Deficit G A 0) → (Fintype.card V : ℝ) ≤ (k:ℝ)^(3-ξ) → False := by
  have gp : 0 < gain ξ := by unfold gain; positivity
  have gs : gain ξ < ξ := by unfold gain; linarith
  obtain ⟨c,hc,three⟩ := rail (gain ξ) gp
  obtain ⟨scale,depth,search⟩ := no ξ pos small
  filter_upwards [search,Seed.eventually_fits gp gs depth hc] with k search' num
  intro V _ _ G F eq int defi order
  subst k
  obtain ⟨X,minX⟩ := τ_minimum int.empty_notMem
  obtain ⟨b,t,fit,normal,flow⟩ := num (Fintype.card V) (τ_le_univ int.empty_notMem) order
  obtain ⟨z⟩ := arms_exact three fit flow int minX defi
  have len := z.length_upper (ℓ := Fintype.card V) fit int minX defi
    (fun A _ => (card_le_univ A).trans (Nat.le_succ _)) flow.marks flow.small
  exact search' G F X b rfl order int defi minX fit normal z
    (len.trans (Nat.mul_le_mul_right _ (by decide)))

end LargeTransversals.Upper.Cube

end

section

namespace LargeTransversals.Upper.Cube

open Filter Real Finset SimpleGraph

private theorem power_transfer {k n t : ℕ} {α u : ℝ}
    (a : 1/3 ≤ α) (pos : 0 < u) (margin : 1 ≤ α*u)
    (size : max 2 (t^3) ≤ n) (high : (n:ℝ)^α ≤ k) :
    t ≤ k ∧ (n:ℝ) ≤ (k:ℝ)^u := by
  obtain ⟨large,threshold⟩ := max_le_iff.mp size
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have real : 0 < (n:ℝ) := zero_lt_one.trans_le h
  have rise : (n:ℝ) ≤ (k:ℝ)^u := by
    calc
      _ = (n:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (n:ℝ)^(α*u) := rpow_le_rpow_of_exponent_le h margin
      _ = ((n:ℝ)^α)^u := rpow_mul real.le _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg real.le _) high pos.le
  have top : (t:ℝ)^3 ≤ n := by exact_mod_cast threshold
  have bottom : (t:ℝ) ≤ (n:ℝ)^α := by
    calc
      _ = ((t:ℝ)^3)^(1/3:ℝ) := by
        rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ t)]
        norm_num
      _ ≤ (n:ℝ)^(1/3:ℝ) := rpow_le_rpow (by positivity) top (by norm_num)
      _ ≤ _ := rpow_le_rpow_of_exponent_le h a
  exact ⟨by exact_mod_cast bottom.trans high,rise⟩

/-- Pass from the order inequality for large transversal number to the
uniform power form. The exponent loss is independently prescribed. -/
theorem exponent_of_iteration
    (no : NoArms.{0}) (ε : ℝ) (small : 0 < ε) :
    Exponent (1/3 + ε) := by
  let ξ : ℝ := min ε (1/1000)
  have pos : 0 < ξ := lt_min small (by norm_num)
  have tiny : ξ ≤ 1/1000 := min_le_right _ _
  have large : ξ ≤ ε := min_le_left _ _
  have rise : 0 < 3 - ξ := by linarith
  have margin : 1 ≤ (1/3 + ε)*(3-ξ) := by
    nlinarith only [tiny,large,pos,small]
  obtain ⟨N,order⟩ := eventually_atTop.mp (no_small Rail.three no ξ pos tiny)
  refine ⟨max 2 (N^3),?_⟩
  intro V _ _ size G F inter optimal
  by_contra! high
  obtain ⟨kbig,enough⟩ := power_transfer (by linarith) rise margin size high
  exact order _ kbig G F rfl inter optimal enough

end LargeTransversals.Upper.Cube

end
