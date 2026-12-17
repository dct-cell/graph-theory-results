module

public import LPTLCT.Upper.Sectors.FreshPart1

@[expose] public section

section

noncomputable section

/-!
# Uniform numerical inputs for searches with several groups

The variable m counts labels before the deletions of this generation.
The variable s counts their groups. The common issuing cost is a separate
integer, equal to k divided by the eighth power of the binary logarithm.
-/

namespace LargeTransversals.Upper.Cube.Number

open Filter Search Real

/-- A tag cap measured in units of the current physical mesh. -/
def cap (ξ : ℝ) (k g : ℕ) : ℕ := ⌈(k:ℝ)^(2 - ξ + 1000*η ξ) / (g:ℝ)⌉₊

def volume (ξ : ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)^(2 - ξ + gain ξ)⌋₊

/-- This threshold is independent of the number of groups, the track,
the length of the marked cycle and the current generation. -/
structure Scale (ξ : ℝ) (k : ℕ) : Prop extends ClockBill.Large ξ k 8 where
  supply : (k:ℝ)^(1 - η ξ/1000) ≤ ((k / logK k ^ 8 : ℕ):ℝ)

structure Layer (ξ : ℝ) (k m s : ℕ) : Prop where
  mlo : (k:ℝ)^(1 - η ξ) ≤ m
  mhi : (m:ℝ) ≤ (k:ℝ)^(2 - ξ + η ξ)
  groups : (s:ℝ) * (k:ℝ)^(1 - 100*η ξ) ≤ m

structure Mesh (ξ : ℝ) (k n d g m : ℕ) : Prop where
  order : (n:ℝ) ≤ (k:ℝ)^(3 - ξ)
  small : g ≤ d
  length : d ≤ n
  lower : (k:ℝ) ≤ (g:ℝ) * (k:ℝ)^(η ξ)
  density : m ≤ 2*n/d + 1

variable {ξ : ℝ} {k m s n d g : ℕ}

theorem eventually_scale (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Scale ξ k := by
  have ep : 0 < η ξ / 1000 := by unfold η; positivity
  have lim : η ξ / 1000 ≤ 1 := by unfold η; linarith
  filter_upwards [ClockBill.eventually_large pos small 8, ArmScale.eventually_div ep lim 8]
    with k large enough
  exact ⟨large,enough⟩

namespace Scale

variable (a : Scale ξ k)
include a

theorem log_le : (logK k:ℝ) ≤ (k:ℝ)^(η ξ) :=
  (a.logs k (Nat.le_self_pow (by decide) _)).trans
    (a.mono (by unfold ClockBill.margin; linarith only [a.eta_pos]))

theorem constant {z : ℝ} (hz : z ≤ 1000000) : z ≤ (k:ℝ)^(η ξ) :=
  (hz.trans a.fixed).trans
    (a.mono (by unfold ClockBill.margin; linarith only [a.eta_pos]))

theorem order_cube (h : (n:ℝ) ≤ (k:ℝ)^(3 - ξ)) : n ≤ k^3 := by
  have le := h.trans (a.mono (show 3 - ξ ≤ (3:ℝ) by linarith only [a.pos]))
  norm_num at le
  exact_mod_cast le

theorem labels_pos (l : Layer ξ k m s) : 0 < m :=
  Nat.cast_pos.mp ((rpow_pos_of_pos a.kpos _).trans_le l.mlo)

theorem mesh_pos (h : Mesh ξ k n d g m) : 0 < g := by
  have e := a.kpos.trans_le h.lower
  exact Nat.cast_pos.mp (pos_of_mul_pos_left e (rpow_pos_of_pos a.kpos _).le)

theorem mesh_lower (h : Mesh ξ k n d g m) : (k:ℝ)^(1 - η ξ) ≤ g := by
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos a.kpos (η ξ))
  rw [← rpow_add a.kpos, sub_add_cancel, rpow_one]
  exact h.lower

end Scale

end LargeTransversals.Upper.Cube.Number

end

end

section

noncomputable section

/-! # Losses from two and three simultaneous group choices -/

namespace LargeTransversals.Upper.Cube.Number.Scale

open Filter Search Real

variable {ξ : ℝ} {k m s h t : ℕ} (a : Scale ξ k)
include a

theorem group_count (l : Layer ξ k m s) :
    (s:ℝ) ≤ (k:ℝ)^(1 - ξ + 101*η ξ) := by
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos a.kpos (1 - 100*η ξ))
  refine l.groups.trans (l.mhi.trans ?_)
  rw [← rpow_add a.kpos, show 1-ξ+101*η ξ + (1-100*η ξ) = 2-ξ+η ξ by ring]

/-- Paying one factor s with the number of labels preserves the dependence
on m also at the smallest levels. -/
theorem group_pay (l : Layer ξ k m s) {x y : ℝ}
    (e : x ≤ 1 - 100*η ξ + y) :
    (s:ℝ) * (k:ℝ)^x ≤ (m:ℝ) * (k:ℝ)^y := by
  calc
    _ ≤ (s:ℝ) * (k:ℝ)^(1 - 100*η ξ + y) :=
      mul_le_mul_of_nonneg_left (a.mono e) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [rpow_add a.kpos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right l.groups (rpow_pos_of_pos a.kpos _).le

theorem square (l : Layer ξ k m s) :
    (s:ℝ)^2 ≤ (m:ℝ) * (k:ℝ)^(-ξ + 201*η ξ) := by
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (a.group_count l) (Nat.cast_nonneg _)).trans
    (a.group_pay l (by linarith))

theorem cube (l : Layer ξ k m s) :
    (s:ℝ)^3 ≤ (m:ℝ) * (k:ℝ)^(1 - 2*ξ + 302*η ξ) := by
  rw [pow_succ]
  refine (mul_le_mul (a.square l) (a.group_count l) (Nat.cast_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_assoc,← rpow_add a.kpos]
  congr 2
  ring

theorem log_charge (ht : t ≤ 100 * logK k) :
    (t:ℝ) ≤ (k:ℝ)^(2*η ξ) := by
  have le : (t:ℝ) ≤ 100 * (logK k:ℝ) := by exact_mod_cast ht
  rw [two_mul,rpow_add a.kpos]
  exact le.trans (mul_le_mul (a.constant (by norm_num)) a.log_le
    (Nat.cast_nonneg _) (by positivity))

/-- The bisection, off-track conflicts and preliminary deletions can
all be paid out of the same one percent of the original labels. -/
theorem erase_scaled (l : Layer ξ k m s) (ht : t ≤ 100 * logK k) :
    100 * (t*s^2) ≤ m := by
  have le : (100:ℝ) * ((t:ℝ) * (s:ℝ)^2) ≤ (m:ℝ) := by
    calc
      _ ≤ 100 * ((k:ℝ)^(2*η ξ) * ((m:ℝ) * (k:ℝ)^(-ξ + 201*η ξ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (a.log_charge ht) (a.square l)
          (by positivity) (by positivity)) (by norm_num)
      _ = (m:ℝ) * (100 * (k:ℝ)^(2*η ξ + (-ξ + 201*η ξ))) := by
        rw [rpow_add a.kpos (2*η ξ) (-ξ + 201*η ξ)]
        ring
      _ ≤ (m:ℝ) * (k:ℝ)^((0:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply a.jump (by norm_num)
        unfold ClockBill.margin η
        linarith only [a.pos]
      _ = _ := by rw [rpow_zero,mul_one]
  exact_mod_cast le

theorem erase (l : Layer ξ k m s) :
    (24*3*logK k + 6 + 4) * s^2 ≤ m / 100 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  rw [Nat.mul_comm _ 100]
  exact a.erase_scaled l (by have := a.loglo; omega)

/-- Cost of the incidences left by cross-group coincidences. -/
theorem cross_scaled (l : Layer ξ k m s) (ht : t ≤ 100 * logK k) :
    ((s^3*t : ℕ):ℝ) ≤ (m:ℝ) * (k:ℝ)^(1 - ξ/2) := by
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul (a.cube l) (a.log_charge ht) (Nat.cast_nonneg _)
    (by positivity)).trans ?_
  rw [mul_assoc,← rpow_add a.kpos]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply a.mono
  unfold η
  linarith only [a.pos]

theorem cross (l : Layer ξ k m s) :
    ((s^3*(36*logK k + 3) : ℕ):ℝ) ≤ (m:ℝ) * (k:ℝ)^(1 - ξ/2) :=
  a.cross_scaled l (by have := a.loglo; omega)

/-- A single label's allowance absorbs any fixed factor up to one
million at the terminal scale. -/
theorem issue {z : ℝ} (hz : z ≤ 1000000)
    (hs : (k:ℝ)^(1 - η ξ/1000) ≤ (h:ℝ)) :
    z * (k:ℝ)^(1 - ξ/20) ≤ (h:ℝ) := by
  refine (a.jump hz ?_).trans hs
  unfold ClockBill.margin η
  linarith only [a.pos]

theorem terminal (m : ℕ) (hs : (k:ℝ)^(1 - η ξ/1000) ≤ (h:ℝ)) :
    (m:ℝ) * (k:ℝ)^(1 - ξ/20) ≤ (m:ℝ)*h/1000 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr
  rw [mul_assoc, mul_comm _ (1000:ℝ)]
  exact mul_le_mul_of_nonneg_left (a.issue (by norm_num) hs) (Nat.cast_nonneg _)

theorem terminal_nat (ht : (t:ℝ) ≤ m * (k:ℝ)^(1 - ξ/20))
    (hs : (k:ℝ)^(1 - η ξ/1000) ≤ (h:ℝ)) :
    1000*t ≤ m*h := by
  have paid := (le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mp (ht.trans (a.terminal m hs))
  rw [mul_comm] at paid
  exact_mod_cast paid

theorem terminal_standard (m : ℕ) :
    (m:ℝ) * (k:ℝ)^(1 - ξ/20) ≤ (m:ℝ)*((k / logK k ^ 8 : ℕ):ℝ)/1000 :=
  a.terminal m a.supply

end LargeTransversals.Upper.Cube.Number.Scale

end

end

section

noncomputable section

/-!
# Controlling the sizes of regions and the number of occupied targets

The estimate for occupied targets is multiplied by g before absorption.
In particular the same threshold works if g is much larger than k.
-/

namespace LargeTransversals.Upper.Cube.Number

open Real Search

variable {ξ : ℝ} {k n d g m s A b : ℕ}

namespace Mesh

theorem mass (h : Mesh ξ k n d g m) : g*m ≤ 3*n := by
  calc
    _ ≤ d*(2*n/d + 1) := Nat.mul_le_mul h.small h.density
    _ = d*(2*n/d) + d := by ring
    _ ≤ 2*n+n := Nat.add_le_add (Nat.mul_div_le _ _) h.length
    _ = _ := by ring

theorem count (h : Mesh ξ k n d g m) :
    g*(n/g + m) ≤ 4*n := by
  rw [Nat.mul_add]
  have := h.mass
  have := Nat.mul_div_le n g
  omega

end Mesh

namespace Scale

variable (a : Scale ξ k)
include a

theorem grid (h : Mesh ξ k n d g m) :
    (n:ℝ)/g ≤ (k:ℝ)^(2 - ξ + η ξ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (a.mesh_pos h))).mpr
  refine h.order.trans ?_
  calc
    _ = (k:ℝ)^(2-ξ+η ξ) * (k:ℝ)^(1-η ξ) := by
      rw [← rpow_add a.kpos]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (a.mesh_lower h) (by positivity)

theorem grid_nat (h : Mesh ξ k n d g m) :
    ((n/g:ℕ):ℝ) ≤ (k:ℝ)^(2 - ξ + η ξ) := by
  apply le_trans _ (a.grid h)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (a.mesh_pos h))).mpr
  exact_mod_cast Nat.div_mul_le_self n g

theorem grid_mass (h : Mesh ξ k n d g m) :
    (g:ℝ)*((n:ℝ)/g + m) ≤ 4*(n:ℝ) := by
  have nz : (g:ℝ) ≠ 0 := (Nat.cast_pos.mpr (a.mesh_pos h) : (0:ℝ)<g).ne'
  have le : (g:ℝ)*m ≤ 3*(n:ℝ) := by exact_mod_cast h.mass
  rw [mul_add,mul_div_cancel₀ _ nz]
  linarith only [le]

theorem cap_lower (h : Mesh ξ k n d g m) :
    (k:ℝ)^(2 - ξ + 1000*η ξ) ≤ (g:ℝ) * (cap ξ k g:ℝ) := by
  rw [mul_comm (g:ℝ)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (a.mesh_pos h))).mp (Nat.le_ceil _)

theorem retire (l : Layer ξ k m s) (h : Mesh ξ k n d g m)
    (oc : (A:ℝ) ≤ (s:ℝ)*((n:ℝ)/g+m)*(k:ℝ)^(5*η ξ)) :
    100*A ≤ cap ξ k g*m := by
  have e : 400 * (k:ℝ)^(3 - ξ + 5*η ξ) ≤
      (k:ℝ)^(1 - 100*η ξ) * (k:ℝ)^(2 - ξ + 1000*η ξ) := by
    rw [← rpow_add a.kpos]
    apply a.jump (by norm_num)
    unfold ClockBill.margin
    linarith only [a.eta_pos]
  have bound : (g:ℝ)*(100*A) ≤ (g:ℝ)*(cap ξ k g*m) := by
    calc
      _ ≤ (g:ℝ)*(100*((s:ℝ)*((n:ℝ)/g+m)*(k:ℝ)^(5*η ξ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left oc (by norm_num))
          (Nat.cast_nonneg _)
      _ = (s:ℝ) * (100*((g:ℝ)*((n:ℝ)/g+m))*(k:ℝ)^(5*η ξ)) := by ring
      _ ≤ (s:ℝ) * (100*(4*(k:ℝ)^(3-ξ))*(k:ℝ)^(5*η ξ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((a.grid_mass h).trans (mul_le_mul_of_nonneg_left h.order (by norm_num)))
            (by norm_num)) (by positivity)) (Nat.cast_nonneg _)
      _ = (s:ℝ)*(400 * (k:ℝ)^(3 - ξ + 5*η ξ)) := by
        rw [rpow_add a.kpos (3-ξ)]
        ring
      _ ≤ (s:ℝ)*((k:ℝ)^(1 - 100*η ξ) * (k:ℝ)^(2 - ξ + 1000*η ξ)) :=
        mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
      _ ≤ (m:ℝ)*((g:ℝ)*cap ξ k g) := by
        rw [← mul_assoc]
        exact mul_le_mul l.groups (a.cap_lower h) (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left bound (Nat.cast_pos.mpr (a.mesh_pos h))

theorem retire_nat (l : Layer ξ k m s) (h : Mesh ξ k n d g m)
    (oc : (A:ℝ) ≤ ((s*(n/g+m) : ℕ):ℝ)*(k:ℝ)^(5*η ξ)) :
    100*A ≤ cap ξ k g*m := by
  apply a.retire l h
  rw [Nat.cast_mul,Nat.cast_add] at oc
  have bounded : ((n/g:ℕ):ℝ) ≤ (n:ℝ)/g :=
    (le_div_iff₀ (Nat.cast_pos.mpr (a.mesh_pos h))).mpr (by exact_mod_cast Nat.div_mul_le_self n g)
  exact oc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left bounded _) (Nat.cast_nonneg _)) (by positivity))

theorem retired (l : Layer ξ k m s) (h : Mesh ξ k n d g m)
    (oc : (A:ℝ) ≤ ((s*(n/g+m) : ℕ):ℝ)*(k:ℝ)^(5*η ξ))
    (over : (cap ξ k g + 1)*b ≤ A) : b ≤ m/100 := by
  have cap_pos : 0 < cap ξ k g := by
    have e := (rpow_pos_of_pos a.kpos _).trans_le (a.cap_lower h)
    exact Nat.cast_pos.mp (pos_of_mul_pos_right e (Nat.cast_nonneg _))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  apply Nat.le_of_mul_le_mul_left _ cap_pos
  calc
    _ = 100*(cap ξ k g*b) := by ring
    _ ≤ 100*A := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right b (Nat.le_succ _)).trans over)
    _ ≤ _ := a.retire_nat l h oc

theorem bulky (l : Layer ξ k m s) (ord : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) :
    100*n ≤ (volume ξ k+1)*m := by
  have bound : (k:ℝ)^(2 - ξ + gain ξ) ≤ (volume ξ k:ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have e : 100*(n:ℝ) ≤ ((volume ξ k:ℝ) + 1)*(m:ℝ) := by
    refine (mul_le_mul_of_nonneg_left ord (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    refine (a.jump (by norm_num) ?_).trans (a.prod_lower bound l.mlo)
    unfold ClockBill.margin gain η
    linarith only [a.pos]
  exact_mod_cast e

theorem oversized (l : Layer ξ k m s) (ord : (n:ℝ) ≤ (k:ℝ)^(3-ξ))
    (over : (volume ξ k+1)*b ≤ n) : b ≤ m/100 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (volume ξ k))
  calc
    _ = 100*((volume ξ k+1)*b) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ 100*n := Nat.mul_le_mul_left _ over
    _ ≤ _ := a.bulky l ord

end Scale

end LargeTransversals.Upper.Cube.Number

end

end

section

noncomputable section

/-!
# The additional separator and the old reservation

The private cuts and joint frontier exclude few vertices. The old
reservation is added only once, after the cuts have been summed. A
logarithmic factor in the terminal count is paid from the remaining slack.
-/

namespace LargeTransversals.Upper.Cube.Number.Scale

open Real Search

variable {ξ : ℝ} {k m s b u f w X n depth g C h : ℕ} (a : Scale ξ k)
include a

theorem pins (l : Layer ξ k m s) (hf : f ≤ 10*m) :
    (f:ℝ) ≤ (k:ℝ)^(2 - ξ + 2*η ξ) := by
  have le : (f:ℝ) ≤ 10*(m:ℝ) := by exact_mod_cast hf
  refine le.trans ((mul_le_mul_of_nonneg_left l.mhi (by norm_num)).trans ?_)
  apply a.jump (by norm_num)
  unfold ClockBill.margin
  linarith only [a.eta_pos]

theorem separator (l : Layer ξ k m s)
    (hb : (b:ℝ) ≤ (s:ℝ)*(k:ℝ)^(2 - ξ + 500*η ξ)) :
    (b:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/2) := by
  apply hb.trans (a.group_pay l ?_)
  unfold η
  linarith only [a.pos]

theorem tags (l : Layer ξ k m s)
    (hb : (b:ℝ) ≤ (k:ℝ)^(2 - ξ + 500*η ξ)) :
    ((b*s:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/2) := by
  apply a.separator l
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-- Combined size of the private cuts and the additional frontier.
The old reservation belongs to neither term. -/
theorem joint (l : Layer ξ k m s) (sc : Bisect.Scale ξ C k)
    (many : 1 ≤ s) (ord : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (time : k ≤ C*g)
    (hf : f ≤ 10*m) (height : depth ≤ 4*logK k)
    (total : (X:ℝ) ≤ (s:ℝ)*(k:ℝ)^(2-ξ+100*η ξ)) :
    ((X + Bisect.amount n g depth s f X:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/2) := by
  have lo : 0 ≤ 100*η ξ := by linarith only [a.eta_pos]
  have hi : 100*η ξ ≤ ξ/100 := by unfold η; linarith only [a.pos]
  exact sc.total_le lo hi many ord time
    ((a.pins l hf).trans (a.mono (by linarith only [a.eta_pos]))) height total l.groups

theorem pin_charge (m : ℕ) (hf : f ≤ 10*m) :
    (f:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/2) := by
  have le : (f:ℝ) ≤ (m:ℝ)*10 := by exact_mod_cast hf.trans_eq (Nat.mul_comm 10 m)
  apply le.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (a.constant (by norm_num)).trans (a.mono ?_)
  unfold η
  linarith only [a.small]

/-- A bound on all stopping vertices, including inherited reservations. -/
theorem stop (hw : (w:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/8)) (hf : f ≤ 10*m)
    (hX : (X:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/2)) :
    ((w+f+X:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10) := by
  have cap : (m:ℝ)*(k:ℝ)^(1 - ξ/2) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/8) :=
    mul_le_mul_of_nonneg_left (a.mono (by linarith only [a.pos])) (Nat.cast_nonneg _)
  push_cast
  calc
    _ ≤ (m:ℝ)*(3*(k:ℝ)^(1 - ξ/8)) := by
      linarith only [hw,(a.pin_charge m hf).trans cap,hX.trans cap]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply a.jump (by norm_num)
      unfold ClockBill.margin η
      linarith only [a.pos]

theorem stop_bound (hw : (w:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/8)) (hf : f ≤ 10*m)
    (hX : (X:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/2)) (hu : u ≤ w + f + X) :
    (u:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10) :=
  (Nat.cast_le.mpr hu).trans (a.stop hw hf hX)

/-- Terminal cells from at most twelve simultaneous crossing sites.
Here the point count is allowed to include the entire stop set. -/
theorem incidences (l : Layer ξ k m s) (height : h ≤ 3*logK k)
    (hb : (b:ℝ) ≤ (k:ℝ)^(2 - ξ + 500*η ξ))
    (hu : (u:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10)) :
    ((b*s + h*(u+12*s^3):ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/12) := by
  have lower : (m:ℝ)*(k:ℝ)^(1 - ξ/2) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10 + 2*η ξ) :=
    mul_le_mul_of_nonneg_left (a.mono (by linarith only [a.pos,a.eta_pos])) (Nat.cast_nonneg _)
  have first := (a.tags l hb).trans lower
  have third : ((h*(12*s^3):ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10 + 2*η ξ) := by
    rw [show h*(12*s^3) = s^3*(12*h) by ring]
    exact (a.cross_scaled l (by omega)).trans lower
  have second : ((h*u:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1 - ξ/10 + 2*η ξ) := by
    rw [Nat.cast_mul, mul_comm, rpow_add a.kpos, ← mul_assoc]
    exact mul_le_mul hu (a.log_charge (by omega)) (Nat.cast_nonneg _) (by positivity)
  rw [Nat.mul_add, Nat.cast_add, Nat.cast_add]
  calc
    _ ≤ (m:ℝ)*(3*(k:ℝ)^(1 - ξ/10 + 2*η ξ)) := by linarith only [first,second,third]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply a.jump (by norm_num)
      unfold ClockBill.margin η
      linarith only [a.pos]

end LargeTransversals.Upper.Cube.Number.Scale

end

end

section

noncomputable section

/-! # Numerical bounds on the actual joint and fresh search data -/

namespace LargeTransversals.Upper.Cube.Number

open Real Finset Search SimpleGraph

variable {ξ : ℝ} {k m s n d g f N C depth : ℕ}
  {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P front : Finset V}
  {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}

theorem Layer.restrict (l : Layer ξ k m s) {r : ℕ} (few : r ≤ s) : Layer ξ k m r :=
  ⟨l.mlo,l.mhi,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)).trans l.groups⟩

theorem cuts_le (q : Joint.Data t) : q.allCuts.card ≤ q.total :=
  card_biUnion_le

theorem stopped_le (q : Joint.Data t) (front : Finset V) :
    (Fresh.stop q front).card ≤ q.wall.card + q.fixed.card + (q.total + front.card) := by
  have u := card_union_le q.wall (q.fixed.image t.p.getVert)
  have v := card_union_le (q.wall ∪ q.fixed.image t.p.getVert) q.allCuts
  have w := card_union_le q.stop front
  have f : (q.fixed.image t.p.getVert).card ≤ q.fixed.card := card_image_le
  have p := cuts_le q
  unfold Fresh.stop
  unfold Joint.Data.stop at w ⊢
  omega

theorem total_cuts (small : ∀ i ∈ q.groups,
    (q.cut i).card ≤ ⌊(k:ℝ)^(2 - ξ + 100*η ξ)⌋₊) :
    (q.total:ℝ) ≤ (q.groups.card:ℝ)*(k:ℝ)^(2 - ξ + 100*η ξ) := by
  have upper : q.total ≤ q.groups.card * ⌊(k:ℝ)^(2 - ξ + 100*η ξ)⌋₊ := by
    simpa only [Joint.Data.total,sum_const,smul_eq_mul] using
      (sum_le_sum (g := fun _ => ⌊(k:ℝ)^(2 - ξ + 100*η ξ)⌋₊) small)
  have raw := (Nat.cast_le (α := ℝ)).mpr upper
  rw [Nat.cast_mul] at raw
  exact raw.trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))

namespace Scale

variable (a : Scale ξ k)
include a

theorem receivers (l : Layer ξ k m s) (h : Mesh ξ k n d g m)
    (track : N ≤ n) (pins : f ≤ 10*m) :
    (Bisect.receivers N g f:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ) := by
  have first : ((N/g:ℕ):ℝ) ≤ (k:ℝ)^(2-ξ+2*η ξ) :=
    (Nat.cast_le.mpr (Nat.div_le_div_right track)).trans
      ((a.grid_nat h).trans (a.mono (by linarith only [a.eta_pos])))
  have second := a.pins l pins
  have third : 1 ≤ (k:ℝ)^(2-ξ+2*η ξ) :=
    one_le_rpow a.base (by linarith only [a.small,a.eta_pos])
  unfold Bisect.receivers
  push_cast
  calc
    _ ≤ 5 * (k:ℝ)^(2-ξ+2*η ξ) := by linarith only [first,second,third]
    _ ≤ _ := a.jump (by norm_num) (by unfold ClockBill.margin; linarith only [a.eta_pos])

theorem joint_total (l : Layer ξ k m s) (sc : Bisect.Scale ξ C k)
    (many : 1 ≤ q.groups.card) (few : q.groups.card ≤ s)
    (ord : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (time : k ≤ C*q.g)
    (pins : q.fixed.card ≤ 10*m) (height : depth ≤ 4*logK k)
    (cuts : ∀ i ∈ q.groups, (q.cut i).card ≤ ⌊(k:ℝ)^(2-ξ+100*η ξ)⌋₊)
    (result : q.Result n depth front) :
    ((q.total + front.card:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/2) :=
  (Nat.cast_le.mpr (Nat.add_le_add_left result.small _)).trans
    (a.joint (l.restrict few) sc many ord time pins height (total_cuts cuts))

theorem fresh_stop (wall : (q.wall.card:ℝ) ≤ m*(k:ℝ)^(1-ξ/8))
    (pins : q.fixed.card ≤ 10*m)
    (cuts : ((q.total + front.card:ℕ):ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/2)) :
    ((Fresh.stop q front).card:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/10) :=
  a.stop_bound wall pins cuts (stopped_le q front)

theorem joint_stop (l : Layer ξ k m s) (sc : Bisect.Scale ξ C k)
    (many : 1 ≤ q.groups.card) (few : q.groups.card ≤ s)
    (ord : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (time : k ≤ C*q.g)
    (wall : (q.wall.card:ℝ) ≤ m*(k:ℝ)^(1-ξ/8)) (pins : q.fixed.card ≤ 10*m)
    (height : depth ≤ 4*logK k)
    (cuts : ∀ i ∈ q.groups, (q.cut i).card ≤ ⌊(k:ℝ)^(2-ξ+100*η ξ)⌋₊)
    (result : q.Result n depth front) :
    ((Fresh.stop q front).card:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/10) :=
  a.fresh_stop wall pins (a.joint_total l sc many few ord time pins height cuts result)

end Scale
end LargeTransversals.Upper.Cube.Number

end

end
