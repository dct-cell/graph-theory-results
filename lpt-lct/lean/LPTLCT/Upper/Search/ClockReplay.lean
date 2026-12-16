module

public import LPTLCT.Upper.Search.CountForm
public import LPTLCT.Upper.Search.LevelPickStep
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup

@[expose] public section

section

noncomputable section

/-!
# Parameters for the time slice and terminal costs

The geometric estimates apply before taking a time slice. The horizon,
retirement test, final loss and final volume retain their integer rounding.
The large-order threshold will depend only on `ξ` and the fixed logarithmic
exponent `c`, so the result is uniform in the current scale and phase.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter

structure Data (ξ x p : ℝ) (k c s : ℕ) (r : Count.Rates) : Prop where
  xlo : 0 ≤ x
  plo : 0 ≤ p
  hi : p ≤ a ξ - x
  order : (r.n : ℝ) ≤ (k : ℝ)^(2 + a ξ)
  time : r.T = ⌈(k : ℝ)^(a ξ - p + 4*η ξ)⌉₊
  limit : r.Z = ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊
  mlo : (k : ℝ)^(1 + p - η ξ) ≤ r.m
  mhi : (r.m : ℝ) ≤ (k : ℝ)^(1 + p + η ξ/8)
  supply : (k : ℝ)^(1 - η ξ/1000) ≤ s
  blocks : (r.blocks : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/2000)
  singles : (r.singles : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/2000)
  factor : r.factor ≤ logK k ^ c
  obstacles : (r.obstacles : ℝ) ≤ r.m * (k : ℝ)^(1 - α₀ ξ/2)
  wall : (r.wall : ℝ) ≤ (k : ℝ)^(1 + a ξ + p + 15*η ξ) + r.m * (k : ℝ)^(1 - α₀ ξ/2)
  banCost : r.banCost ≤ r.m * s / 1000
  prefixBlocks : r.prefixBlocks ≤ r.m * logK k ^ c
  prefixCost : r.prefixCost * logK k ^ (3*c+3) ≤ s

/-- The interface used at each search level. -/
def Good (ξ : ℝ) (k c : ℕ) : Prop :=
  ∀ {x p : ℝ} {s : ℕ} {r : Count.Rates}, Data ξ x p k c s r →
    r.Fits (r.m/3) (s/10) ⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊

def chosen (ξ p : ℝ) (k m : ℕ) : ℕ := if p < a ξ / 2 then Q ξ k else m / 3

/-- The row count handed to the physical stage is chosen after all the
numerical charging tests. Its values match both alternatives of `Level`. -/
structure Bounds (ξ x p : ℝ) (k s : ℕ) (r : Count.Rates) : Prop where
  fits : r.Fits (r.m/3) (s/10) ⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊
  mlo : (k:ℝ)^(1 + p - 2*η ξ) ≤ ((r.m/3 : ℕ) : ℝ)
  mhi : (r.m:ℝ) ≤ (k:ℝ)^(1 + p + η ξ)
  q : Q ξ k ≤ r.m/3
  pool : (r.m : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/2000) →
    ((r.singles + r.first r.blocks : ℕ) : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/1000)

end LargeTransversals.Upper.Search.ClockBill

end

end

section

noncomputable section

/-!
# A uniform conversion from powers of the binary logarithm

The same threshold works at every choice of the variable exponents
`x,p`. In particular the count inequalities can be applied again after
a new generation has selected its own exponents.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter Real

variable {ξ δ : ℝ} {k c : ℕ}

/-- A fixed real multiple of any fixed power of the binary logarithm
is eventually absorbed by an arbitrarily small power. -/
theorem eventually_polylog (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, D * (logK k : ℝ)^c ≤ (k : ℝ)^δ := by
  let e := δ / ((c:ℝ)+1)
  have pe : 0 < e := by unfold e; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),Parents.eventually_log pe,
    Parents.eventually_power pe D] with k hk logs fixed
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : (logK k : ℝ) ≤ (k : ℝ)^e := logs k (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ (k : ℝ)^e * ((k : ℝ)^e)^c :=
      mul_le_mul fixed (pow_le_pow_left₀ (Nat.cast_nonneg _) hl c)
        (by positivity) (by positivity)
    _ = (k : ℝ)^δ := by
      rw [← rpow_mul_natCast hp.le,← rpow_add hp]
      congr 1
      unfold e
      field_simp
      ring

/-- A weighted multiplicity can be absorbed before dividing by the
weights. No positive lower bound on the quantity being counted is needed. -/
theorem eventually_log_ratio (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ {u v m : ℝ}, 0 ≤ m → u + δ ≤ v →
      (k : ℝ)^v ≤ m * (D * (logK k : ℝ)^c) → (k : ℝ)^u ≤ m := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),eventually_polylog c D hd] with k hk slack
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos := zero_lt_one.trans_le one
  intro u v m hm gap lower
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pos δ)
  rw [← rpow_add pos]
  exact (rpow_le_rpow_of_exponent_le one gap).trans
    (lower.trans (mul_le_mul_of_nonneg_left slack hm))

theorem eventually_log_product (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ {u v q : ℝ}, u + δ ≤ v →
      q ≤ (k : ℝ)^u * (D * (logK k : ℝ)^c) → q ≤ (k : ℝ)^v := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),eventually_polylog c D hd] with k hk slack
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos := zero_lt_one.trans_le one
  intro u v q gap upper
  refine (upper.trans (mul_le_mul_of_nonneg_left slack (rpow_pos_of_pos pos u).le)).trans ?_
  rw [← rpow_add pos]
  exact rpow_le_rpow_of_exponent_le one gap

def margin (ξ : ℝ) := η ξ / 10000

/-- Sufficient consequences of taking the order parameter large. -/
structure Large (ξ : ℝ) (k c : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  base : 1 ≤ (k : ℝ)
  loglo : 20 ≤ logK k
  fixed : 1000000 ≤ (k : ℝ)^margin ξ
  factor : (logK k : ℝ)^c ≤ (k : ℝ)^margin ξ
  logs : ∀ n : ℕ, n ≤ k^3 → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^margin ξ

theorem eventually_large (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Large ξ k c := by
  have hm : 0 < margin ξ := by unfold margin η; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop ((2:ℕ)^20),
    Parents.eventually_power hm 1000000,eventually_polylog c 1 hm,Parents.eventually_log hm]
    with k hk hlo fix fac logs
  have low : 20 ≤ logK k := (Nat.le_log_of_pow_le (by decide) hlo).trans (Nat.le_succ _)
  exact ⟨hξ,hs,by exact_mod_cast hk,low,fix,by simpa only [one_mul] using fac,logs⟩

namespace Large

variable (g : Large ξ k c)
include g

theorem kpos : (0:ℝ) < k := zero_lt_one.trans_le g.base

theorem eta_pos : 0 < η ξ := by
  have := g.pos
  unfold η
  positivity

theorem margin_pos : 0 < margin ξ := by
  unfold margin
  exact div_pos g.eta_pos (by norm_num)

theorem mono {u v : ℝ} (h : u ≤ v) : (k:ℝ)^u ≤ (k:ℝ)^v :=
  rpow_le_rpow_of_exponent_le g.base h

theorem jump {u v D : ℝ} (small : D ≤ 1000000) (gap : u + margin ξ ≤ v) :
    D * (k:ℝ)^u ≤ (k:ℝ)^v := by
  calc
    _ ≤ (k:ℝ)^margin ξ * (k:ℝ)^u :=
      mul_le_mul_of_nonneg_right (small.trans g.fixed) (rpow_pos_of_pos g.kpos _).le
    _ ≤ _ := by rw [← rpow_add g.kpos,add_comm]; exact g.mono gap

theorem prod {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ (k:ℝ)^x) (hby : b ≤ (k:ℝ)^y) :
    a * b ≤ (k:ℝ)^(x+y) := by
  rw [rpow_add g.kpos]
  exact mul_le_mul hax hby hb (ha.trans hax)

theorem prod_lower {a b x y : ℝ}
    (hax : (k:ℝ)^x ≤ a) (hby : (k:ℝ)^y ≤ b) :
    (k:ℝ)^(x+y) ≤ a * b := by
  rw [rpow_add g.kpos]
  exact mul_le_mul hax hby (rpow_pos_of_pos g.kpos y).le ((rpow_pos_of_pos g.kpos x).le.trans hax)

end Large
end LargeTransversals.Upper.Search.ClockBill

end

end

section

/-!
# Finite charging inequalities for the search

The only logarithmic square comes from the two clearance counts.
All inequalities are over natural numbers, before any asymptotic estimate.
-/

namespace LargeTransversals.Upper.Search.ClockBill

variable {r : Count.Rates} {s volume : ℕ}

/-- Sufficient numerical room, keeping the horizon multiplied through.
The constants leave slack for both the average and the six-way tests. -/
structure Room (r : Count.Rates) (s volume : ℕ) : Prop where
  time : 0 < r.T
  rows : 6 ≤ r.m
  retire : 6 * r.occupied ≤ (r.Z + 1) * r.m
  bulky : 6 * r.n ≤ (volume + 1) * r.m
  ban : 1000 * r.banCost ≤ r.m * s
  prefixes : 1000 * (r.first r.prefixBlocks * r.prefixCost) ≤ r.m * s
  walls : 1000 * r.wall ≤ r.m * s
  clearance : 100000 * ((r.occupied + r.obstacles) * r.log^2) ≤ r.m * s
  front : 10000 * (r.log * r.n) ≤ r.T * (r.m * s)

theorem log_pos (r : Count.Rates) : 1 ≤ r.log := Nat.succ_pos _

theorem slots_le (r : Count.Rates) :
    r.slots ≤ 9 * (r.occupied + r.obstacles) * r.log := by
  have h := Nat.mul_le_mul_left (r.occupied+r.obstacles) (log_pos r)
  unfold Count.Rates.slots
  linarith only [h]

theorem ordinary_le (r : Count.Rates) :
    r.ordinary + 4 * r.slots ≤ r.wall + 134 * ((r.occupied+r.obstacles) * r.log^2) := by
  have q := slots_le r
  have sq := Nat.mul_le_mul_right r.log q
  have sl := Nat.mul_le_mul_left r.slots (log_pos r)
  have bulk := Nat.mul_le_mul_left ((r.occupied+r.obstacles)*r.log) (log_pos r)
  have spare := Nat.zero_le (r.obstacles*r.log)
  unfold Count.Rates.ordinary
  linarith only [sq,sl,bulk,spare]

theorem Room.fixed (h : Room r s volume) :
    100 * (r.fixed + 4 * r.slots) ≤ r.m * s := by
  unfold Count.Rates.fixed
  linarith only [ordinary_le r,h.walls,h.clearance,h.ban,h.prefixes,Nat.zero_le (r.m*s)]

theorem Room.costly (h : Room r s volume) :
    6 * r.bill ≤ r.T * ((s/10 + 1) * r.m) := by
  have stat := Nat.mul_le_mul_left r.T h.fixed
  have n : r.n ≤ r.log * r.n := by simpa using Nat.mul_le_mul_right r.n (log_pos r)
  have rounded : s ≤ 10 * (s / 10 + 1) := by omega
  have room := Nat.mul_le_mul_left r.T (Nat.mul_le_mul_right r.m rounded)
  unfold Count.Rates.bill Count.Rates.waiting
  linarith only [stat,h.front,n,room,Nat.zero_le (r.T * (r.m * s))]

theorem Room.fits (h : Room r s volume) : r.Fits (r.m/3) (s/10) volume where
  time := h.time
  retire := h.retire
  costly := h.costly
  bulky := h.bulky
  enough := by have := h.rows; omega

/-- The two prefix factors are absorbed by the explicit logarithmic
saving at a protected starting interval. -/
theorem prefix_le {L c : ℕ} (low : 20 ≤ L)
    (nf : r.factor ≤ L ^ c) (np : r.prefixBlocks ≤ r.m * L ^ c)
    (cost : r.prefixCost * L ^ (3*c+3) ≤ s) :
    1000 * (r.first r.prefixBlocks * r.prefixCost) ≤ r.m * s := by
  have lp : 1 ≤ L := by omega
  have factor : 1 ≤ L^c := Nat.one_le_pow _ _ (by omega)
  have m := Nat.mul_le_mul_left r.m factor
  have size : r.m + r.prefixBlocks ≤ 2 * r.m * L^c := by linarith only [m,np]
  have power : 2000 * (L^c * L^c) ≤ L^(3*c+3) := by
    have three : 2000 ≤ L^3 := (by decide : 2000 ≤ 20^3).trans (Nat.pow_le_pow_left low _)
    refine (Nat.mul_le_mul_right _ three).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right lp (by omega)
  calc
    _ ≤ 1000 * ((2 * r.m * L^c * L^c) * r.prefixCost) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul size nf))
    _ = r.m * (r.prefixCost * (2000 * (L^c * L^c))) := by ring
    _ ≤ r.m * (r.prefixCost * L^(3*c+3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power)
    _ ≤ _ := Nat.mul_le_mul_left _ cost

end LargeTransversals.Upper.Search.ClockBill

end

section

/-!
# Uniform power estimates for rows and blocks

The slot and wall terms are first compared with the same per-row
reference quantity. This keeps the logarithmic square away from the
horizon term and avoids any uniformity assumption on the exponent `p`.
-/

namespace LargeTransversals.Upper.Search.ClockBill.Data

open Real

variable {ξ x p : ℝ} {k c s : ℕ} {r : Count.Rates}
  (h : Data ξ x p k c s r) (g : Large ξ k c)

include h

theorem time_lower : (k:ℝ)^(a ξ - p + 4*η ξ) ≤ r.T := by
  rw [h.time]
  exact Nat.le_ceil _

theorem limit_lower : (k:ℝ)^(a ξ - x - p + 4*η ξ) ≤ r.Z := by
  rw [h.limit]
  exact Nat.le_ceil _

include g

theorem positive : 0 < r.T := by
  have hp : (0:ℝ) < r.T := (rpow_pos_of_pos g.kpos _).trans_le h.time_lower
  exact_mod_cast hp

theorem rows : 6 ≤ r.m := by
  have room : (6:ℝ) ≤ (k:ℝ)^margin ξ := (by norm_num : (6:ℝ) ≤ 1000000).trans g.fixed
  have exp : margin ξ ≤ 1+p-η ξ := by
    unfold margin η
    linarith only [g.small,h.plo]
  have n : (6:ℝ) ≤ r.m := room.trans ((g.mono exp).trans h.mlo)
  exact_mod_cast n

theorem lower_third : (k:ℝ)^(1 + p - 2*η ξ) ≤ ((r.m/3 : ℕ) : ℝ) := by
  have size : r.m ≤ 6 * (r.m/3) := by have := h.rows g; omega
  have mul : (r.m:ℝ) ≤ 6 * ((r.m/3 : ℕ) : ℝ) := by exact_mod_cast size
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  exact (g.jump (by norm_num) (by unfold margin; linarith only [g.eta_pos])).trans
    (h.mlo.trans mul)

theorem upper_m : (r.m:ℝ) ≤ (k:ℝ)^(1 + p + η ξ) :=
  h.mhi.trans (g.mono (by linarith only [g.eta_pos]))

theorem quota : Q ξ k ≤ r.m/3 := by
  have e : (Q ξ k:ℝ) ≤ ((r.m/3 : ℕ) : ℝ) :=
    (Nat.floor_le (rpow_pos_of_pos g.kpos _).le).trans
      ((g.mono (by linarith only [h.plo])).trans (h.lower_third g))
  exact_mod_cast e

theorem n_cube : r.n ≤ k^3 := by
  have e : (r.n:ℝ) ≤ (k:ℝ)^(3:ℝ) :=
    h.order.trans (g.mono (by unfold a; linarith only [g.pos]))
  norm_num at e
  exact_mod_cast e

theorem logs : (r.log:ℝ) ≤ (k:ℝ)^margin ξ := g.logs _ (h.n_cube g)

theorem fac : (r.factor:ℝ) ≤ (k:ℝ)^margin ξ :=
  (show (r.factor:ℝ) ≤ (logK k:ℝ)^c by exact_mod_cast h.factor).trans g.factor

/-- The retirement estimate is proved with the actual `x` retained. -/
theorem occupied : (r.occupied:ℝ) ≤ (k:ℝ)^(1 + a ξ - x + η ξ/4) := by
  let e := 1 + a ξ - x + η ξ/8
  have m : (r.m:ℝ) ≤ (k:ℝ)^e :=
    h.mhi.trans (g.mono (by unfold e; linarith only [h.hi]))
  have b : (r.blocks:ℝ) ≤ (k:ℝ)^e :=
    h.blocks.trans (g.mono (by unfold e; linarith only [g.eta_pos]))
  have sum : (r.m:ℝ)+r.blocks ≤ 2*(k:ℝ)^e := by linarith only [m,b]
  unfold Count.Rates.occupied Count.Rates.first
  push_cast
  calc
    _ ≤ 2 * (k:ℝ)^e * (k:ℝ)^margin ξ := mul_le_mul sum (h.fac g)
      (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (k:ℝ)^(e + margin ξ) := by rw [mul_assoc,← rpow_add g.kpos]
    _ ≤ _ := g.jump (by norm_num) (by unfold e margin; linarith only [g.eta_pos])

theorem retire : 6 * r.occupied ≤ (r.Z + 1) * r.m := by
  have room := g.prod_lower h.limit_lower h.mlo
  have bound : (6:ℝ) * r.occupied ≤ (r.Z:ℝ) * r.m := by
    refine (mul_le_mul_of_nonneg_left (h.occupied g) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    exact (g.jump (by norm_num) (by unfold margin; linarith only [g.eta_pos])).trans room
  exact (show 6 * r.occupied ≤ r.Z * r.m by exact_mod_cast bound).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem bulky :
    6 * r.n ≤ (⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊ + 1) * r.m := by
  let e := 1 + a ξ - p + 4*η ξ
  have v : (k:ℝ)^e ≤ (⌊(k:ℝ)^e⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have room := g.prod_lower v h.mlo
  have bound : (6:ℝ)*r.n ≤ ((⌊(k:ℝ)^e⌋₊ : ℝ) + 1) * r.m := by
    refine (mul_le_mul_of_nonneg_left h.order (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    exact (g.jump (by norm_num) (by unfold e margin; linarith only [g.eta_pos])).trans room
  exact_mod_cast bound

theorem front : 10000 * (r.log*r.n) ≤ r.T * (r.m*s) := by
  have room := g.prod_lower h.time_lower (g.prod_lower h.mlo h.supply)
  have charge := g.prod (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h.logs g) h.order
  have e : (10000:ℝ)*((r.log:ℝ)*r.n) ≤ (r.T:ℝ)*((r.m:ℝ)*s) := by
    refine (mul_le_mul_of_nonneg_left charge (by norm_num : (0:ℝ) ≤ 10000)).trans ?_
    exact (g.jump (by norm_num) (by unfold margin; linarith only [g.eta_pos])).trans room
  exact_mod_cast e

theorem walls : 1000 * r.wall ≤ r.m*s := by
  let e := 1 - α₀ ξ/2
  have raw : (k:ℝ)^(1 + a ξ + p + 15*η ξ) ≤ (r.m:ℝ) * (k:ℝ)^e := by
    refine (g.mono ?_).trans (g.prod_lower h.mlo le_rfl)
    unfold e a η α₀
    linarith only [g.pos,g.small]
  have wall : (r.wall:ℝ) ≤ 2 * ((r.m:ℝ) * (k:ℝ)^e) := by
    refine h.wall.trans ?_
    change (k:ℝ)^(1+a ξ+p+15*η ξ)+(r.m:ℝ)*(k:ℝ)^e ≤ _
    linarith only [raw]
  have saved : (2000:ℝ) * (k:ℝ)^e ≤ s :=
    (g.jump (by norm_num) (by unfold e α₀ margin η; linarith only [g.pos])).trans h.supply
  have bound : (1000:ℝ)*r.wall ≤ (r.m:ℝ)*s := by
    linarith only [wall,mul_le_mul_of_nonneg_left saved (Nat.cast_nonneg r.m)]
  exact_mod_cast bound

theorem clearance : 100000 * ((r.occupied + r.obstacles) * r.log^2) ≤ r.m*s := by
  let e := 1 - α₀ ξ/2
  have occ : (r.occupied:ℝ) ≤ (r.m:ℝ) * (k:ℝ)^e := by
    refine (h.occupied g).trans ((g.mono ?_).trans (g.prod_lower h.mlo le_rfl))
    unfold e a η α₀
    linarith only [g.pos,g.small,h.xlo,h.plo]
  have obs : (r.obstacles:ℝ) ≤ (r.m:ℝ) * (k:ℝ)^e := h.obstacles
  have both : (r.occupied:ℝ) + r.obstacles ≤ 2 * ((r.m:ℝ)*(k:ℝ)^e) := by
    linarith only [occ,obs]
  have logs : (r.log:ℝ)^2 ≤ (k:ℝ)^(margin ξ + margin ξ) := by
    rw [pow_two]
    exact g.prod (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h.logs g) (h.logs g)
  have saved : (200000:ℝ) * (k:ℝ)^(e + (margin ξ + margin ξ)) ≤ s :=
    (g.jump (by norm_num) (by unfold e α₀ margin η; linarith only [g.pos])).trans h.supply
  have bound : (100000:ℝ) * (((r.occupied:ℝ)+r.obstacles)*(r.log:ℝ)^2) ≤ (r.m:ℝ)*s := by
    calc
      _ ≤ 100000 * (2 * ((r.m:ℝ)*(k:ℝ)^e) * (k:ℝ)^(margin ξ + margin ξ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul both logs (by positivity) (by positivity))
          (by norm_num)
      _ = (r.m:ℝ) * (200000 * (k:ℝ)^(e + (margin ξ + margin ξ))) := by
        rw [rpow_add g.kpos e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left saved (Nat.cast_nonneg _)
  exact_mod_cast bound

theorem room : Room r s ⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊ where
  time := h.positive g
  rows := h.rows g
  retire := h.retire g
  bulky := h.bulky g
  ban := by
    have p := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mp h.banCost
    rwa [Nat.mul_comm]
  prefixes := prefix_le g.loglo h.factor h.prefixBlocks h.prefixCost
  walls := h.walls g
  clearance := h.clearance g
  front := h.front g

end LargeTransversals.Upper.Search.ClockBill.Data

end

section

noncomputable section

/-!
# Numerical conclusion of the search estimates

The threshold for the inequalities depends on the fixed slack and the
logarithmic exponent. The number of selected rows can subsequently be
reduced to the exact quota required in a low phase.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter Real Finset

variable {ξ x p : ℝ} {k c s : ℕ} {r : Count.Rates}

/-- The extra one allows an out-of-range coordinate convention in the
implementation of a path. All such coordinates map to its last vertex. -/
theorem Data.pool_plus (h : Data ξ x p k c s r) (g : Large ξ k c)
    (spacing : (r.m:ℝ) ≤ (k:ℝ)^(1 + a ξ - x + η ξ/2000)) :
    ((r.singles + r.first r.blocks + 1 : ℕ) : ℝ) ≤ (k:ℝ)^(1 + a ξ - x + η ξ/1000) := by
  let u := 1 + a ξ - x + η ξ/2000
  let t := (k:ℝ)^u
  let z := (k:ℝ)^margin ξ
  have one : 1 ≤ t :=
    one_le_rpow g.base (by unfold u; linarith only [g.eta_pos,h.plo,h.hi])
  have large : 1 ≤ z := one_le_rpow g.base g.margin_pos.le
  have sum : (r.m:ℝ)+r.blocks ≤ 2*t := by
    unfold t u
    linarith only [spacing,h.blocks]
  have prep : ((r.m:ℝ)+r.blocks)*r.factor ≤ 2*t*z :=
    mul_le_mul sum (h.fac g) (Nat.cast_nonneg _) (by linarith only [one])
  have single : (r.singles:ℝ) ≤ t := h.singles
  have base : t ≤ t*z := le_mul_of_one_le_right (by linarith only [one]) large
  unfold Count.Rates.first
  push_cast
  calc
    _ ≤ 4*(t*z) := by linarith only [prep,single,base,one]
    _ = 4*(k:ℝ)^(u + margin ξ) := by rw [rpow_add g.kpos]
    _ ≤ _ := g.jump (by norm_num) (by unfold margin u; linarith only [g.eta_pos])

theorem Data.bounds (h : Data ξ x p k c s r) (g : Large ξ k c) :
    Bounds ξ x p k s r where
  fits := (h.room g).fits
  mlo := h.lower_third g
  mhi := h.upper_m g
  q := h.quota g
  pool spacing := (Nat.cast_le.mpr (Nat.le_add_right _ 1)).trans (h.pool_plus g spacing)

theorem bounds (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {x p : ℝ} {s : ℕ} {r : Count.Rates},
      Data ξ x p k c s r → Bounds ξ x p k s r := by
  filter_upwards [eventually_large hξ hs c] with _ g
  intro _ _ _ _ d
  exact d.bounds g

/-- The three numerical tests and the guaranteed remainder, uniformly
for all current rows and times. -/
theorem fits (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {x p : ℝ} {s : ℕ} {r : Count.Rates},
      Data ξ x p k c s r →
        r.Fits (r.m/3) (s/10) ⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊ := by
  filter_upwards [bounds hξ hs c] with _ all
  intro _ _ _ _ d
  exact (all d).fits

theorem good (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Good ξ k c := fits hξ hs c

namespace Bounds

variable (h : Bounds ξ x p k s r)
include h

theorem chosen_le : chosen ξ p k r.m ≤ r.m/3 := by
  unfold chosen
  split
  · exact h.q
  · exact le_rfl

theorem large_count (high : a ξ / 2 ≤ p) :
    (k:ℝ)^(1 + p - 2*η ξ) ≤ chosen ξ p k r.m ∧
      (chosen ξ p k r.m : ℝ) ≤ (k:ℝ)^(1 + p + η ξ) := by
  rw [chosen,ite_eq_right (not_lt.mpr high)]
  exact ⟨h.mlo,(Nat.cast_le.mpr (Nat.div_le_self _ _)).trans h.mhi⟩

theorem subset {A : Type*} {K : Finset A} (count : r.m/3 ≤ K.card) :
    ∃ U ⊆ K, U.card = chosen ξ p k r.m :=
  exists_subset_card_eq (h.chosen_le.trans count)

/-- Directly enumerate a subset of the surviving indices in order. -/
def selection {A : Type*} [LinearOrder A] (K : Finset A) (count : r.m/3 ≤ K.card) :
    Fin (chosen ξ p k r.m) ↪o A :=
  K.orderEmbOfCardLe (h.chosen_le.trans count)

theorem selection_mem {A : Type*} [LinearOrder A] {K : Finset A}
    (count : r.m/3 ≤ K.card) (i : Fin (chosen ξ p k r.m)) :
    h.selection K count i ∈ K :=
  K.orderEmbOfCardLe_mem _ _

/-- The selection as an existential statement for a downstream construction. -/
theorem reindex {A : Type*} [LinearOrder A] {K : Finset A} (count : r.m/3 ≤ K.card) :
    ∃ f : Fin (chosen ξ p k r.m) ↪o A, ∀ i, f i ∈ K :=
  ⟨h.selection K count,h.selection_mem count⟩

end Bounds
end LargeTransversals.Upper.Search.ClockBill

end

end

section

noncomputable section

/-!
# Initial and later schedules

The horizon stays below the same initial length allowance for every
nonnegative phase. The loss of the selection step applies to a gate
count of exponent at least `1+p-η/3`.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter Real

def horizon (ξ p : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)^(a ξ - p + 4*η ξ)⌉₊
def limit (ξ x p : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)^(a ξ - x - p + 4*η ξ)⌉₊
def volume (ξ p : ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)^(1 + a ξ - p + 4*η ξ)⌋₊

/-- One threshold independent of the phase, row count and cost. -/
structure Scale (ξ : ℝ) (k c : ℕ) : Prop where
  large : Large ξ k c
  wide : 2000 ≤ logK k
  «prefix» : logK k ^ (3*c+11) ≤ k
  firstRows : (k:ℝ)^(1 - η ξ) ≤ ((k / logK k ^ 28 : ℕ) : ℝ)
  firstSupply : (k:ℝ)^(1 - η ξ / 1000) ≤ ((k / logK k ^ 8 : ℕ) : ℝ)
  time : ∀ p : ℝ, 0 ≤ p → horizon ξ p k ≤ k / logK k ^ 12

variable {ξ x p : ℝ} {k c : ℕ}

theorem eventually_scale (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Scale ξ k c := by
  have hη : 0 < η ξ := by unfold η; positivity
  have tiny : η ξ ≤ 1 := by unfold η; linarith
  filter_upwards [eventually_large hξ hs c,eventually_ge_atTop (2^2000:ℕ),
    eventually_polylog (3*c+11) 1 (show (0:ℝ) < 1 by norm_num),
    ArmScale.eventually_div hη tiny 28,
    ArmScale.eventually_div (show 0 < η ξ/1000 by positivity) (by linarith) 8,
    ArmScale.eventually_div (show (0:ℝ) < 1/10 by norm_num) (by norm_num) 12]
    with k large wide pref rows supply time
  have log : 2000 ≤ logK k :=
    (Nat.le_log_of_pow_le (by decide) wide).trans (Nat.le_succ _)
  rw [one_mul,rpow_one] at pref
  refine ⟨large,log,by exact_mod_cast pref,rows,supply,?_⟩
  intro p hp
  apply Nat.ceil_le.mpr
  exact (large.mono (by unfold a η; linarith only [hp,hξ,hs])).trans time

namespace Scale

variable (g : Scale ξ k c)
include g

theorem limit_le (xlo : 0 ≤ x) : limit ξ x p k ≤ horizon ξ p k :=
  Nat.ceil_mono (g.large.mono (by linarith only [xlo]))

theorem lim_time (xlo : 0 ≤ x) (plo : 0 ≤ p) :
    limit ξ x p k ≤ k / logK k ^ 12 :=
  (g.limit_le xlo).trans (g.time p plo)

theorem next_rows {n m N : ℕ} (hn : n ≤ k^3)
    (many : N ≤ 128 * pickRadix ξ k * (Nat.log 2 n + 1)^3 * m)
    (mass : (k:ℝ)^(1 + p - η ξ/3) ≤ N) :
    (k:ℝ)^(1 + p - η ξ) ≤ m := by
  have hp := g.large.kpos
  have ep := g.large.eta_pos
  have logs : (logK n:ℝ) ≤ (k:ℝ)^margin ξ := g.large.logs _ hn
  have cube : (logK n:ℝ)^3 ≤ (k:ℝ)^(margin ξ + margin ξ + margin ξ) := by
    rw [pow_succ,pow_two]
    exact g.large.prod (by positivity) (by positivity)
      (g.large.prod (by positivity) (by positivity) logs logs) logs
  have rad : (pickRadix ξ k:ℝ) ≤ 2 * (k:ℝ)^(η ξ/2) :=
    PickScale.ceil_bound g.large.base (by positivity) le_rfl
  have scale : (128:ℝ) * pickRadix ξ k * (logK n:ℝ)^3 ≤ (k:ℝ)^(2*η ξ/3) := by
    calc
      _ ≤ 128 * (2 * (k:ℝ)^(η ξ/2)) *
          (k:ℝ)^(margin ξ + margin ξ + margin ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left rad (by norm_num)) cube
          (by positivity) (by positivity)
      _ = 256 * (k:ℝ)^(η ξ/2 + (margin ξ + margin ξ + margin ξ)) := by
        rw [rpow_add hp (η ξ / 2)]; ring
      _ ≤ _ := g.large.jump (by norm_num) (by unfold margin; linarith only [ep])
  have count : (N:ℝ) ≤ 128 * (pickRadix ξ k:ℝ) * (logK n:ℝ)^3 * m := by
    unfold logK
    exact_mod_cast many
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (2*η ξ/3))
  rw [← rpow_add hp,show 2*η ξ/3 + (1+p-η ξ) = 1+p-η ξ/3 by ring]
  exact mass.trans (count.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)))

theorem cube {n : ℕ} (hn : (n:ℝ) ≤ (k:ℝ)^(2+a ξ)) : n ≤ k^3 := by
  have lower := hn.trans (g.large.mono (show 2+a ξ ≤ (3:ℝ) by
    unfold a
    linarith only [g.large.pos]))
  norm_num at lower
  exact_mod_cast lower

theorem factor {f : ℕ} (h : f ≤ logK k^c) : (f:ℝ) ≤ (k:ℝ)^(η ξ/1000) :=
  (show (f:ℝ) ≤ (logK k:ℝ)^c by exact_mod_cast h).trans
    (g.large.factor.trans (g.large.mono (by unfold margin; linarith only [g.large.eta_pos])))

end Scale
end LargeTransversals.Upper.Search.ClockBill

end

end

section

/-!
# Availability at every step of a reverse trace

A trace can be extended after inspecting the present path and choosing
the direction of the next cut. All older cuts leave the pivot and both
candidate edge sets intact. In a missing slot the new singleton is
outside every previously restored interval, including an interval of
an untagged first pivot.
-/

namespace LargeTransversals.Upper.Clock.Book

variable {I : Type*} {B : Book I} {i : I} {x c b e start : ℕ}
variable {L : List (Move I)} {m : Move I}

theorem Ticket.early (h : B.Ticket i x c b) : B.send x < b :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right h.positive) h.arrive

theorem Ticket.both (h : B.Ticket i x c b) (active : B.live i = true ∨ x ∉ B.tags i) :
    (∃ a, a < x ∧ B.Choice i x a) ∧ (∃ z, x < z ∧ B.Choice i x z) := by
  obtain ⟨⟨a,ax,ha⟩,⟨z,xz,hz⟩⟩ := choose_both h.ready
  exact ⟨⟨a,ax,Or.inl ⟨active,ha⟩⟩,⟨z,xz,Or.inl ⟨active,hz⟩⟩⟩

theorem singleton (missing : B.live i = false) (tag : x ∈ B.tags i) :
    B.Choice i x x :=
  Or.inr ⟨missing,tag,rfl⟩

theorem Choice.chosen (h : B.Choice i x e) (active : B.live i = true ∨ x ∉ B.tags i) :
    Chosen (B.tags i) B.time x (B.send x) e := by
  rcases h with ⟨_,he⟩ | ⟨miss,hx,_⟩
  · exact he
  · rcases active with h | h
    · simp [miss] at h
    · exact (h hx).elim

theorem Choice.eq (h : B.Choice i x e) (missing : B.live i = false) (tag : x ∈ B.tags i) :
    e = x := by
  rcases h with ⟨h,_⟩ | ⟨_,_,h⟩
  · simp [missing,tag] at h
  · exact h

theorem Choice.mem (h : B.Choice i x e) : e ∈ B.tags i := by
  rcases h with ⟨_,he⟩ | ⟨_,hx,rfl⟩
  · exact (paid he.1).1
  · exact hx

theorem Choice.inRange (h : B.Choice i x e) : InRange (B.tags i) x := by
  rcases h with ⟨_,he⟩ | ⟨_,hx,_⟩
  · exact he.1.inRange
  · exact inRange_of_mem hx

theorem Ticket.spent (h : B.Ticket i x c b) (chi : B.Choice i x e) :
    B.time e + Nat.dist x e ≤ B.send x := by
  rcases chi with ⟨_,he⟩ | ⟨_,hx,rfl⟩
  · exact (paid he.1).2.1
  · simpa only [Nat.dist_self,Nat.add_zero] using h.tagged hx

theorem Ticket.pay (h : B.Ticket i x c b) (chi : B.Choice i x e) :
    B.time e + Nat.dist x e + c ≤ b :=
  (Nat.add_le_add_right (h.spent chi) _).trans h.arrive

theorem Ticket.decrease (h : B.Ticket i x c b) (chi : B.Choice i x e) : B.time e < b :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (h.spent chi)) h.early

/-- Stored facts about any move already performed. -/
structure Used (B : Book I) (b : ℕ) (m : Move I) : Prop where
  choice : B.Choice m.slot m.pivot m.guard
  positive : 0 < m.charge
  last : b ≤ B.time m.guard
  spent : B.time m.guard + m.gap ≤ B.send m.pivot

theorem Used.sent (h : B.Used b m) : B.time m.guard ≤ B.send m.pivot :=
  (Nat.le_add_right _ _).trans h.spent

theorem Trace.used (h : B.Trace start L b) (m : Move I) (hm : m ∈ L) : B.Used b m := by
  induction h with
  | nil => simp at hm
  | @append L b a before pay reg chi ih =>
    rcases List.mem_append.mp hm with old | last
    · have u := ih old
      exact ⟨u.choice,u.positive,(pay.decrease chi).le.trans u.last,u.spent⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨chi,pay.positive,le_rfl,pay.spent chi⟩

/-- The telescoping charge includes the current guard's full remaining
time, all links used and all gap lengths simultaneously. -/
theorem Trace.budget (h : B.Trace start L b) : b + (L.map Move.cost).sum ≤ start := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    have sp : B.time m.guard + m.cost ≤ b := by
      rw [Move.cost,Move.gap,← Nat.add_assoc]
      exact pay.pay chi
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

/-- One older move cannot damage any eligible cut at a new recorded source. -/
theorem Used.available (old : B.Used b m) (pay : B.Ticket i x c b)
    (tag : x ∈ B.tags i) : B.Available m i x := by
  have lt := pay.early.trans_le old.last
  have fresh : x ≠ m.pivot := by
    intro eq
    have hh := old.sent
    rw [← eq] at hh
    exact Nat.not_lt_of_ge hh lt
  refine ⟨lt,fresh,?_,?_⟩
  · by_cases hs : i = m.slot
    · subst i
      have time := pay.tagged tag
      rcases old.choice with ⟨_,guard⟩ | ⟨_,_,same⟩
      · have out := no_earlier_inside guard tag (time.trans_lt lt)
        have other : x ≠ m.guard := by
          intro eq
          exact (Nat.not_le_of_gt (time.trans_lt lt)) (le_of_eq (congrArg B.time eq.symm))
        omega
      · omega
    · have pos := inRange_of_mem tag
      have dis := pos.separate pos old.choice.inRange (inRange_of_mem old.choice.mem)
        (B.apart _ _ hs)
      omega
  · intro live e he
    by_cases hs : i = m.slot
    · subst i
      exact (Clock.intact (old.choice.chosen (Or.inl live)) fresh tag (pay.tagged tag) lt he).2
    · have dis := he.inRange.separate (inRange_of_mem (paid he).1) old.choice.inRange
        (inRange_of_mem old.choice.mem) (B.apart _ _ hs)
      omega

/-- The first pivot need not have a tag. All others are strictly outside
the old cuts; their live candidates always have intact edges. -/
theorem Trace.available (h : B.Trace start L b) (pay : B.Ticket i x c b)
    (reg : L ≠ [] → x ∈ B.tags i) (m : Move I) (hm : m ∈ L) : B.Available m i x :=
  (h.used m hm).available pay (reg (List.ne_nil_of_mem hm))

/-- A transmitting pivot and hence its off-circle tree cannot recur. -/
theorem Trace.nodup (h : B.Trace start L b) : (L.map Move.pivot).Nodup := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    rw [List.map_append,List.map_singleton,List.nodup_append_comm,List.singleton_append,
      List.nodup_cons]
    refine ⟨?_,ih⟩
    intro mem
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp mem
    exact (before.available pay reg n hn).fresh eq.symm

/-- Versions useful when the trace has already been built. -/
theorem Trace.pairwise (h : B.Trace start L b) :
    L.Pairwise (fun a m => B.Available a m.slot m.pivot) := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    rw [List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    exact before.available pay reg a ha

end LargeTransversals.Upper.Clock.Book

end
