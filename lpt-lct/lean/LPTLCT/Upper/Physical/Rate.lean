module

public import LPTLCT.Upper.Search.RamseyTrim
public import LPTLCT.Upper.Physical.ShortRows

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Numerical interface for the concentrated side of the last search -/

open Search Filter

/-- The terminal-degree decrement in each phase. -/
def lambda (ξ p : ℝ) := if p < Search.a ξ / 2 then Search.jump ξ p else Search.a ξ - 2*p

/-- The factor four from separating the starts, and two binary ranges. -/
def classLoss (k : ℕ) : ℕ := 4 * (4 * Search.logK k)^2

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T}

/-- A common order range, separated row starts and enough receiving
lines per terminal to apply the closing argument. -/
structure Concentrated (ξ p : ℝ) (k : ℕ) (C : Class A) : Prop where
  clear : C.ClearStarts
  pruned : C.Pruned m (classLoss k)
  degree : (k:ℝ)^(1-p-lambda ξ p-4*Search.η ξ) ≤ (C.degree:ℝ)
  rows : ∀ i ∈ C.rows, (k:ℝ)^(1-Search.η ξ) ≤ ((C.terms i).card:ℝ)

def Concentration : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/1000 → ∀ᶠ k : ℕ in atTop,
    ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)) (D X : Finset V) (x : ℝ),
    Search.Global G F D X ξ x k → ∀ (p : ℝ) (m s : ℕ) (R : Search.Field G F D m s (Search.logK k)),
      Search.Level ξ x p k m s R →
        Search.Advance ξ x p k R ∨
        ∃ A : LineFamily R (s/10) (Search.maxLine ξ p k), ∃ C : Class A, Concentrated ξ p k C

end LargeTransversals.Upper.Physical

end

end

section

namespace LargeTransversals.Upper.Physical
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-!
# Uniform bounds for the physical argument

Our exponents can vary with the underlying graph. All losses from constant
factors and from rounding will be charged to the single margin sl ξ.
The inequalities about the discrete parameters have integer conclusions.
-/

namespace Rate

def sl (ξ : ℝ) := η ξ / 100

structure Large (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  base : 1 < (k:ℝ)
  logs : ∀ n : ℕ, n ≤ k^3 → (logK n : ℝ) ≤ (k:ℝ)^sl ξ
  constants : (10:ℝ)^40 ≤ (k:ℝ)^sl ξ
  lower : 10^6 ≤ logK k

variable {ξ x y z p q : ℝ} {k m n d : ℕ}

theorem eventually_large (h : 0 < ξ) (hi : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Large ξ k := by
  have pos : 0 < sl ξ := by unfold sl η; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^((10:ℕ)^6)),
    Search.Parents.eventually_log pos, Search.Parents.eventually_power pos (10^40)] with k hk size logs c
  exact ⟨h,hi,by exact_mod_cast hk,logs,c,
    Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) size)⟩

def UB (k m : ℕ) (x : ℝ) : Prop := (m:ℝ) ≤ (k:ℝ)^x
def LB (k m : ℕ) (x : ℝ) : Prop := (k:ℝ)^x ≤ (m:ℝ)

lemma LB.val (h : LB k m x) : (k:ℝ)^x ≤ (m:ℝ) := h
lemma UB.val (h : UB k m x) : (m:ℝ) ≤ (k:ℝ)^x := h
lemma LB.enlarge (h : LB k m x) (eq : m ≤ n) : LB k n x :=
  h.val.trans (by exact_mod_cast eq)
lemma UB.shrink (h : UB k m x) (eq : n ≤ m) : UB k n x :=
  le_trans (by exact_mod_cast eq : (n:ℝ) ≤ m) h.val

lemma Large.one (g : Large ξ k) : (1:ℝ) ≤ k := g.base.le
lemma Large.kpos (g : Large ξ k) : (0:ℝ) < k := zero_lt_one.trans g.base
lemma Large.k2 (g : Large ξ k) : 2 ≤ k := by exact_mod_cast g.base
lemma Large.ηpos (g : Large ξ k) : 0 < η ξ := by have := g.pos; unfold η; positivity
lemma Large.slpos (g : Large ξ k) : 0 < sl ξ := by have := g.ηpos; unfold sl; positivity
lemma Large.constant (g : Large ξ k) (m : ℕ) (hm : m ≤ 10^40) : UB k m (sl ξ) :=
  le_trans (by exact_mod_cast hm : (m:ℝ) ≤ 10^40) g.constants
lemma Large.log_le (g : Large ξ k) : UB k (logK k) (sl ξ) :=
  g.logs _ (Nat.le_self_pow (by decide) _)
lemma Large.own (g : Large ξ k) : UB k k 1 ∧ LB k k 1 := by
  have _ := g.base
  simp [UB,LB]

lemma UB.mono (h : UB k m x) (g : Large ξ k) (le : x ≤ y) : UB k m y :=
  h.val.trans (rpow_le_rpow_of_exponent_le g.one le)

lemma LB.mono (h : LB k m x) (g : Large ξ k) (le : y ≤ x) : LB k m y :=
  (rpow_le_rpow_of_exponent_le g.one le).trans h.val

lemma LB.pos (h : LB k m x) (g : Large ξ k) : 0 < m := by
  exact_mod_cast (rpow_pos_of_pos g.kpos _).trans_le h.val

lemma UB.mul (a : UB k m x) (b : UB k n y) (g : Large ξ k) : UB k (m*n) (x+y) := by
  rw [UB,Nat.cast_mul,rpow_add g.kpos]
  exact mul_le_mul a.val b.val (Nat.cast_nonneg _) (rpow_pos_of_pos g.kpos _).le

lemma LB.mul (a : LB k m x) (b : LB k n y) (g : Large ξ k) : LB k (m*n) (x+y) := by
  rw [LB,Nat.cast_mul,rpow_add g.kpos]
  exact mul_le_mul a.val b.val (rpow_pos_of_pos g.kpos _).le (Nat.cast_nonneg _)

lemma UB.power (a : UB k m x) (n : ℕ) : UB k (m^n) (x*n) := by
  rw [UB,Nat.cast_pow,rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) a.val n

lemma LB.power (a : LB k m x) (n : ℕ) : LB k (m^n) (x*n) := by
  rw [LB,Nat.cast_pow,rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (rpow_nonneg (Nat.cast_nonneg _) _) a.val n

lemma UB.le (a : UB k m x) (b : LB k n y) (g : Large ξ k) (le : x ≤ y) : m ≤ n := by
  exact_mod_cast ((a.mono g le).val.trans b.val)

lemma UB.lt (a : UB k m x) (b : LB k n y) (g : Large ξ k) (lt : x < y) : m < n := by
  exact_mod_cast ((a.val.trans_lt (rpow_lt_rpow_of_exponent_lt g.base lt)).trans_le b.val)

lemma UB.add (a : UB k m x) (b : UB k n y) (g : Large ξ k)
    (l : x + sl ξ ≤ z) (r : y + sl ξ ≤ z) : UB k (m+n) z := by
  have both : m+n ≤ 2*max m n := by omega
  have M : UB k (max m n) (z-sl ξ) := by
    unfold UB
    rw [Nat.cast_max]
    exact max_le (a.mono g (by linarith)).val (b.mono g (by linarith)).val
  exact ((g.constant 2 (by decide)).mul M g).mono g (by linarith) |>.shrink both

lemma LB.remove (h : LB k m x) (g : Large ξ k) (upper : UB k d y)
    (pos : 0 < d) (le : z + y + sl ξ ≤ x) (lo : 0 ≤ z) : LB k (m/d) z := by
  let r := (k:ℝ)^z
  have ok := one_le_rpow g.one lo
  have half := rpow_le_rpow_of_exponent_le g.one le
  rw [rpow_add g.kpos,rpow_add g.kpos] at half
  have D : (0:ℝ) < d := by exact_mod_cast pos
  have eq : ((m:ℝ)/d) < (↑(m/d) : ℝ)+1 := by
    rw [div_lt_iff₀ D]
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ m pos :
      m < (m/d+1)*d)
  have goal : r*2*(d:ℝ) ≤ m := by
    apply le_trans _ (half.trans h.val)
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left upper.val (by unfold r; positivity))
      ((by norm_num : (2:ℝ) ≤ 10^40).trans g.constants) (by positivity) (by positivity)
  have h₂ := (le_div_iff₀ D).mpr goal
  exact show r ≤ (↑(m/d) : ℝ) by change 1 ≤ r at ok; linarith

def down (k : ℕ) (x : ℝ) := ⌊(k:ℝ)^x⌋₊
def up (k : ℕ) (x : ℝ) := ⌈(k:ℝ)^x⌉₊

lemma Large.down_lo (g : Large ξ k) (h : sl ξ ≤ x) : LB k (down k x) (x-sl ξ) :=
  Search.Parents.rpow_le_floor g.one ((by norm_num : (2:ℝ) ≤ 10^40).trans g.constants) (by linarith) (by linarith)
lemma down_hi (k : ℕ) (x : ℝ) : UB k (down k x) x :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
lemma up_lo (k : ℕ) (x : ℝ) : LB k (up k x) x := Nat.le_ceil _
lemma Large.up_hi (g : Large ξ k) (h : 0 ≤ x) : UB k (up k x) (x+sl ξ) := by
  have a := one_le_rpow g.one h
  have b := Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) x)
  rw [UB,up,rpow_add g.kpos]
  have t : (2:ℝ) ≤ (k:ℝ)^(sl ξ) := (by norm_num : (2:ℝ) ≤ 10^40).trans g.constants
  linarith only [a,b,mul_le_mul_of_nonneg_left t (rpow_pos_of_pos g.kpos x).le]

end Rate
end
end LargeTransversals.Upper.Physical

end

section

namespace LargeTransversals.Upper.Physical.Rate
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-! ## Exponents for the final two applications of the collector

We use the same dyadic class for both applications. The exponent F
measures the actual line lengths. The derived parameter μ measures
the saving relative to the upper bound f. The exponent v measures
the circumference of the block missed by the second member.
-/

def f (ξ p : ℝ) := a ξ - p
def δ (ξ p : ℝ) := max 0 (κ ξ + Physical.lambda ξ p) + 2*α₀ ξ

structure Phase (ξ p : ℝ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  stage : p = 0 ∨ κ ξ + 3*α₀ ξ ≤ p
  top : p ≤ a ξ

structure Lines (ξ p F : ℝ)  : Prop extends Phase ξ p where
  left : 0 ≤ F
  right : F ≤ f ξ p

structure Point (ξ p F v : ℝ)  : Prop extends Lines ξ p F where
  lo : 0 ≤ v
  hi : v ≤ a ξ

def Fits (ξ p F v : ℝ) : Prop := v + (f ξ p - F) ≤ κ ξ + Physical.lambda ξ p + 40*η ξ

variable {ξ p F v : ℝ} {k n : ℕ}

namespace Phase
variable (q : Phase ξ p)
include q

lemma pp : 0 ≤ p := by
  rcases q.stage with h | h
  · exact h.ge
  unfold κ a α₀ at h
  linarith only [h,q.small,q.pos]

lemma lo : 0 ≤ p + Physical.lambda ξ p := by
  have pp := q.pp
  have top := q.top
  have hp := q.pos
  have sm := q.small
  unfold Physical.lambda jump
  split_ifs <;> simp only [κ,α₀,a] at * <;> linarith

lemma hi : p + Physical.lambda ξ p ≤ a ξ / 2 + 2*α₀ ξ := by
  have lo := q.pp
  have high := q.top
  have h := q.pos
  have s := q.small
  unfold Physical.lambda jump
  split_ifs <;> simp only [κ,a,α₀] at * <;> linarith

lemma size : 0 ≤ f ξ p ∧ f ξ p ≤ a ξ :=
  ⟨sub_nonneg.mpr q.top,sub_le_self _ q.pp⟩

omit q in
lemma δpos : 2 * α₀ ξ ≤ δ ξ p := le_add_of_nonneg_left (le_max_left _ _)

omit q in
lemma δlarge : κ ξ + Physical.lambda ξ p + 2*α₀ ξ ≤ δ ξ p := by
  unfold δ
  exact add_le_add_left (le_max_right _ _) _

lemma cost_margin (h : -40*η ξ ≤ κ ξ + Physical.lambda ξ p) :
    ξ ≤ f ξ p - 2 * δ ξ p := by
  have top := q.top
  have h1 := q.pos
  have h2 := q.small
  unfold f δ
  by_cases pos : 0 ≤ κ ξ + Physical.lambda ξ p
  · rw [max_eq_right pos]
    unfold Physical.lambda jump at pos ⊢
    split_ifs at pos ⊢ <;> simp only [κ,a,α₀] at * <;> linarith
  rw [max_eq_left (not_le.mp pos).le]
  unfold Physical.lambda jump at h
  split_ifs at h <;> simp only [κ,a,α₀,η] at * <;> linarith

end Phase

namespace Point
variable (q : Point ξ p F v)
include q

lemma upper : max F v ≤ a ξ := max_le (q.right.trans q.toPhase.size.2) q.hi

lemma room (no : ¬ Fits ξ p F v) :
    a ξ - v + max F v + p + Physical.lambda ξ p + 40*η ξ < 1 := by
  have h := q.pos
  have b := q.toPhase.hi
  unfold Fits f at no
  rcases le_total F v with le | le
  · rw [max_eq_right le]
    unfold a α₀ at b
    unfold a η
    linarith
  rw [max_eq_left le]
  unfold κ a at no
  unfold a
  linarith

lemma saving (ok : Fits ξ p F v) :
    0 ≤ f ξ p - F ∧ α₀ ξ ≤ δ ξ p - (f ξ p - F) ∧ ξ ≤ f ξ p - 2*δ ξ p ∧
    f ξ p ≤ 4/7 := by
  have s := Phase.δlarge (ξ:=ξ) (p:=p)
  have h := q.pos
  have u := q.lo
  have diff := sub_nonneg.mpr q.right
  unfold Fits at ok
  refine ⟨diff,?_,q.toPhase.cost_margin (by linarith),?_⟩
  · unfold α₀ η at *
    linarith
  · have h' := q.toPhase.size.2
    unfold a at h'
    linarith

end Point

/-- Discrete endgame parameters, prior to the choice of any sample. -/
structure Data (ξ p F : ℝ) (k K M N r₀ Δ low : ℕ) : Prop where
  large : Large ξ k
  lines : Lines ξ p F
  stock : LB k K (1 - 2*η ξ)
  stock_hi : UB k K 1
  rows : UB k M (1+p+η ξ)
  gates : UB k N (1+a ξ+η ξ)
  degree : LB k Δ (1-p-Physical.lambda ξ p-5*η ξ)
  row_degree : LB k r₀ (1-η ξ)
  line : LB k low F
  line_hi : UB k low (F + 10*η ξ + sl ξ)

/-- The exponent v is chosen only after the missed member has been fixed. -/
structure AtBlock (ξ v : ℝ) (k c B : ℕ) : Prop where
  lo : 0 ≤ v
  hi : v ≤ a ξ
  long : LB k c (1+v-η ξ)
  short : UB k c (1+v+η ξ)
  dirt : UB k B (1+a ξ-v+2*η ξ)

variable {K M N r₀ Δ low c B : ℕ}

theorem Data.point (h : Data ξ p F k K M N r₀ Δ low)
    (atBlock : AtBlock ξ v k c B) : Point ξ p F v :=
  ⟨h.lines,atBlock.lo,atBlock.hi⟩

end
end LargeTransversals.Upper.Physical.Rate

end

section

noncomputable section

/-!
# Integer budgets when the ordinary sample sees a large block

The test-pair threshold uses the actual line exponent F. Only the width
of a full test uses max F v. When the high-circumference alternative
occurs, its slack absorbs the visits to the missed member. The estimate
for pruning the full receiving table instead uses the bound on p + λ.
-/

namespace LargeTransversals.Upper.Physical.Rate

open Search

variable {ξ p F v : ℝ} {k K M N r₀ Δ low c B : ℕ}

private theorem length_add_two (g : Large ξ k) (nonneg : 0 ≤ v) :
    UB k (up k (v+50*η ξ) + 2) (v+51*η ξ) := by
  have pos := g.ηpos
  refine (g.up_hi (show 0 ≤ v+50*η ξ by linarith)).add
    (g.constant 2 (by decide)) g ?_ ?_ <;> unfold sl <;> linarith

private theorem divide_row_degree (g : Large ξ k) (large : LB k r₀ (1-η ξ)) :
    LB k (r₀/64) (1-2*η ξ) := by
  refine large.remove g (g.constant 64 (by decide)) (by decide) ?_ ?_
  · unfold sl
    linarith only [g.ηpos]
  · unfold η
    linarith only [g.small]

theorem Data.high (q : Data ξ p F k K M N r₀ Δ low) (obs : AtBlock ξ v k c B)
    (bad : ¬Fits ξ p F v) :
    HighBudget K M N r₀ Δ B c (up k (max F v + 25*η ξ)) (up k (F + 15*η ξ))
      (up k (v+50*η ξ)) (r₀/64) := by
  have g := q.large
  have pos := g.ηpos
  have mass := q.stock.mul q.degree g
  have r := g.up_hi (show 0 ≤ max F v + 25*η ξ by
    linarith only [obs.lo,le_max_right F v,pos])
  have t := g.up_hi (show 0 ≤ F + 15*η ξ by linarith only [q.lines.left,pos])
  have len := length_add_two g obs.lo
  have gap := divide_row_degree g q.row_degree
  have slack := (q.point obs).room bad
  refine ⟨mass.pos g,(up_lo _ _).pos g,?_,?_,?_,?_,by omega,?_,?_⟩
  · refine (((g.constant 4 (by decide)).mul q.rows g).mul t g).le mass g ?_
    have length := q.lines.right
    have top := q.lines.toPhase.hi
    simp only [sl,η,f,a,α₀] at length top ⊢
    linarith only [length,top,g.pos]
  · refine (((g.constant 100 (by decide)).mul obs.dirt g).mul r g).le mass g ?_
    unfold sl
    linarith only [slack,pos]
  · have cols : UB k (K+B) (1+a ξ-v+3*η ξ) := by
      refine q.stock_hi.add obs.dirt g ?_ ?_ <;> unfold sl <;> linarith only [obs.hi,pos]
    have base : 2048*(K+B)*up k (max F v + 25*η ξ) ≤ K*r₀ := by
      refine (((g.constant 2048 (by decide)).mul cols g).mul r g).le
        (q.stock.mul q.row_degree g) g ?_
      unfold sl
      linarith only [slack,pos,q.lines.toPhase.lo]
    calc
      _ = 2048*(K+B)*up k (max F v + 25*η ξ)*Δ := by ring
      _ ≤ K*r₀*Δ := Nat.mul_le_mul_right Δ base
      _ = _ := by ring
  · refine ((((g.constant 128 (by decide)).mul len g).mul q.gates g).mul r g).le
      (mass.mul q.row_degree g) g ?_
    have top := q.lines.toPhase.hi
    have width := (q.point obs).upper
    have high := obs.hi
    simp only [sl,η,a,α₀] at top width high ⊢
    linarith only [top,width,high,g.pos]
  · refine len.le gap g ?_
    have high := obs.hi
    simp only [η,a] at high ⊢
    linarith only [high,g.pos]
  · refine obs.short.lt ((up_lo k (v+50*η ξ)).mul gap g) g ?_
    linarith only [pos]

end LargeTransversals.Upper.Physical.Rate

end

end

section

namespace LargeTransversals.Upper.Physical.Rate
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-! ## Numerical tests used in the two collections -/

def span₁ (ξ F v : ℝ) := max F v + 25*η ξ
def count₁ (ξ F v : ℝ) := 1 - max F v - 32*η ξ
def sample₁ (ξ F : ℝ) := F + 12*η ξ
def span₂ (ξ v : ℝ) := v + 130*η ξ
def count₂ (ξ F : ℝ) := 1 - F - 60*η ξ
def sample₂ (ξ : ℝ) := 2*η ξ

/-- The sample has probability k^(-w). The tile has R marks and m
long paths are requested. In the first test all groups are singletons. -/
structure Test (ξ w c₀ : ℝ) (k K Δ low B c R m Λ : ℕ) : Prop where
  stock : 0 < K
  width : 10000 ≤ R
  degree : R ≤ Δ
  probability : LB k R (w + η ξ)
  dirty : 100 * B * R ≤ K * Δ
  cost : 100000*m*R ≤ K
  groups : ((100000000*m*Λ:ℕ):ℝ) ≤ (k:ℝ)^(-w) * (K:ℝ)
  length : (m:ℝ)^(η ξ) * (c:ℝ) <
    c₀ * ((R/3000 * max (R/300) low : ℕ):ℝ) * m

variable {ξ p F v w c₀ ρ t l wLim s₀ : ℝ}
  {k K M N r₀ Δ low c B R m Λ : ℕ}

theorem Large.group_cost (g : Large ξ k)
    (small : UB k m t) (limit : UB k Λ wLim) (many : LB k K s₀)
    (slack : sl ξ + t + wLim ≤ -w+s₀) :
    ((100000000*m*Λ:ℕ):ℝ) ≤ (k:ℝ)^(-w) * (K:ℝ) := by
  have lhs := ((g.constant 100000000 (by decide)).mul small g).mul limit g
  apply (lhs.mono g slack).val.trans
  rw [rpow_add g.kpos]
  exact mul_le_mul_of_nonneg_left many.val (rpow_pos_of_pos g.kpos _).le

/-- Use the lower bound on the total order of a replacement to beat
the circumference. All factors are bounded at a common k. -/
theorem Large.gain (g : Large ξ k) (loss : (k:ℝ)^(-η ξ) ≤ c₀)
    (chains : LB k m t) (many : m ≤ k)
    (gap : LB k (R/3000) ρ) (width : LB k (max (R/300) low) l)
    (current : UB k c (1+v+η ξ))
    (enough : η ξ + (1+v+η ξ) < -η ξ + (ρ+l) + t) :
    (m:ℝ)^(η ξ) * (c:ℝ) < c₀ * ((R/3000 * max (R/300) low : ℕ):ℝ) * m := by
  have le : (m:ℝ)^(η ξ) ≤ (k:ℝ)^(η ξ) :=
    rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr many) g.ηpos.le
  have small := mul_le_mul le current.val (Nat.cast_nonneg _) (rpow_pos_of_pos g.kpos _).le
  have total := (gap.mul width g).val
  have good := mul_le_mul loss total (rpow_pos_of_pos g.kpos _).le
    ((rpow_pos_of_pos g.kpos _).le.trans loss)
  have up := mul_le_mul good chains.val (rpow_pos_of_pos g.kpos _).le
    (mul_nonneg ((rpow_pos_of_pos g.kpos _).le.trans loss) (Nat.cast_nonneg _))
  rw [← rpow_add g.kpos] at small
  rw [← rpow_add g.kpos,← rpow_add g.kpos] at up
  exact (small.trans_lt (rpow_lt_rpow_of_exponent_lt g.base enough)).trans_le up

lemma Large.divide (g : Large ξ k) (r : LB k R ρ) (space : η ξ ≤ ρ) :
    LB k (R/3000) (ρ - sl ξ - sl ξ) ∧ LB k (R/300) (ρ - sl ξ - sl ξ) := by
  have pos := g.ηpos
  constructor
  · exact r.remove g (g.constant 3000 (by decide)) (by decide)
      (by linarith) (by unfold sl; linarith)
  exact r.remove g (g.constant 300 (by decide)) (by decide)
    (by linarith) (by unfold sl; linarith)

lemma Large.tile (g : Large ξ k) (space : η ξ ≤ ρ) (len : ρ ≤ a ξ + 130*η ξ)
    (stage : Phase ξ p) (inc : LB k Δ (1-p-Physical.lambda ξ p-5*η ξ)) :
    10000 ≤ up k ρ ∧ up k ρ ≤ Δ := by
  have pos := g.ηpos
  have first := (g.constant 10000 (by decide)).le (up_lo k ρ) g
    (by unfold sl; linarith)
  refine ⟨first,(g.up_hi (le_trans pos.le space)).le inc g ?_⟩
  have sum := stage.hi
  have h := stage.pos
  unfold a α₀ at sum
  unfold sl
  unfold a η at len
  unfold η
  linarith only [h,sum,len]

lemma Large.steps (g : Large ξ k) (ge : 0 ≤ t) (le : t ≤ a ξ) :
    sl ξ ≤ 1 - t - 60*η ξ ∧ 1 - t - 32*η ξ ≤ 1 := by
  have h := g.pos
  have bound := g.small
  unfold a at le
  unfold sl η
  constructor <;> linarith

theorem Data.ordinary_test (q : Data ξ p F k K M N r₀ Δ low)
    (obs : AtBlock ξ v k c B) (loss : (k:ℝ)^(-η ξ) ≤ c₀)
    (dirty : 100 * B * up k (span₁ ξ F v) ≤ K * Δ) :
    Test ξ (sample₁ ξ F) c₀ k K Δ low B c
      (up k (span₁ ξ F v)) (down k (count₁ ξ F v)) 1 := by
  have pt := q.point obs
  have g := q.large
  have pos := g.ηpos
  have lowMax := pt.left.trans (le_max_left F v)
  have big : η ξ ≤ span₁ ξ F v := by unfold span₁; linarith
  have hi : span₁ ξ F v ≤ a ξ + 130*η ξ := by
    unfold span₁
    linarith only [pt.upper,pos]
  obtain ⟨width,degree⟩ := g.tile big hi pt.toPhase q.degree
  obtain ⟨amount,small⟩ := g.steps lowMax pt.upper
  have height := up_lo k (span₁ ξ F v)
  have spend := down_hi k (count₁ ξ F v)
  have limitOne : UB k 1 0 := by simp [UB]
  refine ⟨q.stock.pos g,width,degree,?_,dirty,?_,?_,?_⟩
  · apply height.mono g
    unfold sample₁ span₁
    linarith only [pos,le_max_left F v]
  · apply (((g.constant 100000 (by decide)).mul spend g).mul
      (g.up_hi (pos.le.trans big)) g).le q.stock g
    unfold sl count₁ span₁
    linarith only [pos]
  · apply g.group_cost spend limitOne q.stock
    unfold sl count₁ sample₁
    linarith only [pos,le_max_left F v]
  · obtain ⟨gap,sep⟩ := g.divide height big
    have min : sl ξ ≤ count₁ ξ F v := by unfold count₁; linarith only [amount,pos]
    apply g.gain loss (g.down_lo min) (spend.le g.own.2 g small)
      gap (sep.enlarge (le_max_left _ _)) obs.short
    unfold span₁ count₁ sl
    linarith only [pos,le_max_right F v]

end
end LargeTransversals.Upper.Physical.Rate

end

section

namespace LargeTransversals.Upper.Physical.Rate
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-! ## The grouped test in the remaining range of circumferences -/

variable {ξ p F v c₀ : ℝ} {k K M N r₀ Δ low c B K' Λ : ℕ}

/-- The grouped sample has size K'. All but a negligible fraction of
its incidences are on rows with at least two full tiles. -/
lemma Data.many (q : Data ξ p F k K M N r₀ Δ low)
    (obs : AtBlock ξ v k c B) (ok : Fits ξ p F v)
    (stock : LB k K' (1 - f ξ p + δ ξ p - 31*η ξ)) :
    4*M*up k (span₂ ξ v) ≤ K'*Δ ∧ 100*B*up k (span₂ ξ v) ≤ K'*Δ := by
  have pt := q.point obs
  have g := q.large
  have pos := g.ηpos
  have ξp := g.pos
  have vpos := obs.lo
  have height := g.up_hi (show 0 ≤ span₂ ξ v by unfold span₂; linarith)
  have total := stock.mul q.degree g
  have dl := Phase.δlarge (ξ:=ξ) (p:=p)
  have below : p+v ≤ a ξ := by
    have lim := pt.toPhase.hi
    have min := pt.right
    have e := g.small
    unfold Fits at ok
    unfold κ a η at ok
    unfold a α₀ at lim
    unfold a
    linarith only [ok,min,lim,ξp,e]
  have fits : sl ξ + (1+a ξ-v+2*η ξ) + (span₂ ξ v + sl ξ) ≤
      (1-f ξ p+δ ξ p-31*η ξ) + (1-p-Physical.lambda ξ p-5*η ξ) := by
    unfold f span₂ sl
    unfold κ α₀ a at dl
    unfold a η
    linarith only [dl,ξp]
  constructor
  · apply (((g.constant 4 (by decide)).mul q.rows g).mul height g).le total g
    linarith only [fits,pos,below]
  exact (((g.constant 100 (by decide)).mul obs.dirt g).mul height g).le total g fits

theorem Data.group_test (q : Data ξ p F k K M N r₀ Δ low)
    (obs : AtBlock ξ v k c B) (ok : Fits ξ p F v)
    (loss : (k:ℝ)^(-η ξ) ≤ c₀)
    (stock : LB k K' (1 - f ξ p + δ ξ p - 31*η ξ))
    (limit : UB k Λ (δ ξ p-(f ξ p-F))) :
    Test ξ (sample₂ ξ) c₀ k K' Δ low B c
      (up k (span₂ ξ v)) (down k (count₂ ξ F)) Λ := by
  have pt := q.point obs
  have g := q.large
  have pos := g.ηpos
  have big : η ξ ≤ span₂ ξ v := by unfold span₂; linarith only [pos,pt.lo]
  have hi : span₂ ξ v ≤ a ξ + 130*η ξ := by unfold span₂; linarith only [pt.hi]
  obtain ⟨width,degree⟩ := g.tile big hi pt.toPhase q.degree
  obtain ⟨amount,small⟩ := g.steps pt.left (pt.right.trans pt.toPhase.size.2)
  have height := up_lo k (span₂ ξ v)
  have spend := down_hi k (count₂ ξ F)
  refine ⟨stock.pos g,width,degree,?_,(q.many obs ok stock).2,?_,?_,?_⟩
  · apply height.mono g
    unfold sample₂ span₂
    linarith only [pos,pt.lo]
  · apply (((g.constant 100000 (by decide)).mul spend g).mul
      (g.up_hi (pos.le.trans big)) g).le stock g
    have slk := Phase.δlarge (ξ:=ξ) (p:=p)
    have ξp := g.pos
    unfold Fits η at ok
    unfold α₀ at slk
    unfold sl count₂ span₂ η
    linarith only [ok,slk,ξp]
  · apply g.group_cost spend limit stock
    unfold sl count₂ sample₂
    linarith only [pos]
  · have gap := (g.divide height big).1
    have qr := q.line.enlarge (le_max_right (up k (span₂ ξ v)/300) low)
    apply g.gain loss (g.down_lo amount)
      (spend.le g.own.2 g (by unfold count₂; linarith only [pos,small])) gap qr obs.short
    unfold span₂ sl
    linarith only [pos]

lemma Data.stock_sample (q : Data ξ p F k K M N r₀ Δ low) : LB k K (sample₁ ξ F + η ξ) := by
  apply q.stock.mono q.large
  have hi := q.lines.right.trans q.lines.toPhase.size.2
  have pos := q.large.pos
  have small := q.large.small
  unfold sample₁ η
  unfold a at hi
  linarith only [hi,pos,small]

lemma Data.stock_group (q : Data ξ p F k K M N r₀ Δ low)
    (stock : LB k K' (1 - f ξ p + δ ξ p - 31*η ξ)) : LB k K' (sample₂ ξ + η ξ) := by
  apply stock.mono q.large
  have hi := q.lines.toPhase.size.2
  have pos := q.large.pos
  have small := q.large.small
  have lower := Phase.δpos (ξ:=ξ) (p:=p)
  unfold α₀ at lower
  unfold a at hi
  unfold sample₂ η
  linarith only [hi,pos,small,lower]

end
end LargeTransversals.Upper.Physical.Rate

end

section

namespace LargeTransversals.Upper.Physical.Rate
open Real Search

variable {ξ w : ℝ} {k K R Δ u m Λ : ℕ}

/-- Convert the fractional sampling guarantee into integer budgets for
the collector. The available sample mass on each tile absorbs rounding. -/
theorem sizes (g : Large ξ k) (hk : 0 < K) (hr : 10000 ≤ R) (hd : R ≤ Δ)
    (hs : 100000*u ≤ K) (hm : 100000*m*R ≤ K)
    (hg : ((100000000*m*Λ : ℕ) : ℝ) ≤ (k:ℝ)^(-w) * (K:ℝ))
    (prob : LB k R (w + η ξ)) :
    Greedy.Sizes K u R Δ ⌊(k:ℝ)^(-w)*R/100⌋₊ Λ m (R/1000) (R/3000) (R/300) := by
  let B := ⌊(k:ℝ)^(-w)*R/100⌋₊
  have sample : 1000 ≤ (k:ℝ)^(-w)*R := by
    calc
      (1000:ℝ) ≤ (10:ℝ)^40 := by norm_num
      _ ≤ (k:ℝ)^sl ξ := g.constants
      _ ≤ (k:ℝ)^η ξ :=
        rpow_le_rpow_of_exponent_le g.one (by unfold sl; linarith only [g.ηpos])
      _ = (k:ℝ)^(-w)*(k:ℝ)^(w + η ξ) := by
        rw [← rpow_add g.kpos,show -w + (w + η ξ) = η ξ by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left prob.val (rpow_nonneg g.kpos.le _)
  have rounded : (k:ℝ)^(-w)*R/100 < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 4 ≤ B := by
    exact_mod_cast (show (4:ℝ) ≤ B by linarith only [sample,rounded])
  apply Greedy.sizes_std hk hr hd hb hs hm
  have room : (k:ℝ)^(-w)*R ≤ 200*(B:ℝ) := by
    linarith only [sample,rounded]
  have first := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg R : (0:ℝ) ≤ R)
  have last := mul_le_mul_of_nonneg_right room (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  push_cast at first
  exact_mod_cast (show (100000:ℝ)*m*Λ*R ≤ (B:ℝ)*K by
    linarith only [first,last,mul_nonneg (Nat.cast_nonneg B : (0:ℝ) ≤ B)
      (Nat.cast_nonneg K : (0:ℝ) ≤ K)])

end LargeTransversals.Upper.Physical.Rate

end
