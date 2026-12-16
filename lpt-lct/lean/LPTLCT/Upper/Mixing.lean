module

public import LPTLCT.Lower.Foundation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

section

/-!
# Finite connection laws

A connection law assigns each requested pair a probability distribution on a
common finite sample space. Its marked vertices include the interior of an
available simple path whenever the marks avoid the terminal set. We record
both the probability of a forbidden mark and the total expected load at each
vertex, for use in the local lemma.
-/

namespace LargeTransversals.Upper.Mix

open Finset
universe u v

structure Routes {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) (S : Finset V) (a b : I → V) (t : ℕ) (z : ℝ) where
  Ω : Type u
  [finite : Fintype Ω]
  [eq : DecidableEq Ω]
  w : I → Ω → ℝ
  nonneg : ∀ i x, 0 ≤ w i x
  row : ∀ i, ∑ x, w i x = 1
  support : Ω → Finset V
  size : ∀ x, (support x).card ≤ 2 * (t + 1)
  path : ∀ i x, 0 < w i x → Disjoint S (support x) →
    ∃ p : G.Walk (a i) (b i), p.IsPath ∧ 2 ≤ p.length ∧
      (p.support.toFinset \ {a i, b i}) ⊆ support x
  bad : ∀ i, (∑ x, if ¬ Disjoint S (support x) then w i x else 0) ≤
    4 * ((t : ℝ) + 1) * z
  load : ∀ v, (∑ i, ∑ x, if v ∈ support x then w i x else 0) ≤
    32 * ((t : ℝ) + 1) * z

attribute [instance] Routes.finite Routes.eq

end LargeTransversals.Upper.Mix

end

section

/-!
# Reversible kernels on finite spaces

The edge weights are unnormalised and may have positive diagonal. This
permits both an ordinary simple walk and a symmetric walk with holding
probability. Only the existence of a state is needed to normalise its row.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

/-- A row-stochastic kernel, with the source as its first index. -/
structure Kernel (V : Type*) [Fintype V] where
  entry : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ entry x y
  row : ∀ x, ∑ y, entry x y = 1

namespace Kernel

variable {V : Type*} [Fintype V]

instance : CoeFun (Kernel V) (fun _ => V → V → ℝ) :=
  ⟨entry⟩

theorem ext {p q : Kernel V} (h : ∀ x y, p x y = q x y) : p = q := by
  cases p
  cases q
  congr
  exact funext fun x => funext fun y => h x y

/-- Expectation of a test function after one step. -/
def act (p : Kernel V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, p x y * f y

theorem act_const (p : Kernel V) (r : ℝ) (x : V) :
    p.act (fun _ => r) x = r := by
  rw [act, ← sum_mul, p.row, one_mul]

theorem act_sub (p : Kernel V) (f g : V → ℝ) (x : V) :
    p.act (fun y => f y - g y) x = p.act f x - p.act g x := by
  simp only [act, mul_sub, sum_sub_distrib]

theorem act_mono (p : Kernel V) {f g : V → ℝ} (le : ∀ x, f x ≤ g x) (x : V) :
    p.act f x ≤ p.act g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le y) (p.nonneg x y)

theorem act_sq_le (p : Kernel V) (f : V → ℝ) (x : V) :
    (p.act f x)^2 ≤ p.act (fun y => (f y)^2) x := by
  let a := p.act f x
  have h : p.act (fun y => 2 * a * f y - a^2) x ≤ p.act (fun y => (f y)^2) x :=
    p.act_mono (fun y => by nlinarith [sq_nonneg (f y - a)]) x
  rw [act_sub, act_const] at h
  have e : p.act (fun y => 2 * a * f y) x = 2 * a * a := by
    change (∑ y, p x y * (2 * a * f y)) = 2 * a * (∑ y, p x y * f y)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e] at h
  change a^2 ≤ _
  linarith

/-- Run the first kernel followed by the second. -/
def comp (p q : Kernel V) : Kernel V where
  entry x y := ∑ z, p x z * q z y
  nonneg x y := sum_nonneg fun z _ => mul_nonneg (p.nonneg _ _) (q.nonneg _ _)
  row x := by
    rw [sum_comm]
    simp only [← mul_sum, q.row, mul_one, p.row]

theorem comp_apply (p q : Kernel V) (x y : V) :
    p.comp q x y = ∑ z, p x z * q z y := rfl

theorem comp_assoc (p q r : Kernel V) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  apply ext
  intro x y
  simp only [comp_apply, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem comp_act (p q : Kernel V) (f : V → ℝ) :
    (p.comp q).act f = p.act (q.act f) := by
  funext x
  simp only [act, comp_apply, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Detailed balance uses the unnormalised masses. -/
def Balanced (p : Kernel V) (d : V → ℝ) : Prop :=
  ∀ x y, d x * p x y = d y * p y x

theorem Balanced.act_sum {p : Kernel V} {d : V → ℝ} (h : p.Balanced d)
    (f : V → ℝ) :
    ∑ x, d x * p.act f x = ∑ y, d y * f y := by
  simp only [act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ x, d y * p y x * f y :=
      sum_congr rfl fun x _ => by rw [h x y]
    _ = d y * f y := by rw [← sum_mul, ← mul_sum, p.row, mul_one]

theorem Balanced.comp {p q : Kernel V} {d : V → ℝ}
    (hp : p.Balanced d) (hq : q.Balanced d) (comm : p.comp q = q.comp p) :
    (p.comp q).Balanced d := by
  intro x y
  conv_rhs => rw [comm]
  simp only [comp_apply, mul_sum, ← mul_assoc]
  exact sum_congr rfl fun z _ => by rw [hp x z, hq y z]; ring

variable [DecidableEq V]

/-- No change of state. -/
def idle (V : Type*) [Fintype V] [DecidableEq V] : Kernel V where
  entry x y := if x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  row x := by simp

@[simp] theorem idle_apply (x y : V) :
    idle V x y = if x = y then 1 else 0 := rfl

@[simp] theorem idle_act (f : V → ℝ) : (idle V).act f = f := by
  funext x
  simp [act]

@[simp] theorem comp_idle (p : Kernel V) : p.comp (idle V) = p := by
  apply ext
  intro x y
  simp [comp_apply]

@[simp] theorem idle_comp (p : Kernel V) : (idle V).comp p = p := by
  apply ext
  intro x y
  simp [comp_apply]

def steps (p : Kernel V) : ℕ → Kernel V
  | 0 => idle V
  | n+1 => p.comp (steps p n)

@[simp] theorem steps_zero (p : Kernel V) : p.steps 0 = idle V := rfl

theorem steps_succ (p : Kernel V) (n : ℕ) :
    p.steps (n + 1) = p.comp (p.steps n) := rfl

theorem comp_steps {p q : Kernel V} (comm : p.comp q = q.comp p) (n : ℕ) :
    p.comp (q.steps n) = (q.steps n).comp p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [steps_succ, ← comp_assoc, comm, comp_assoc, ih, comp_assoc]

theorem steps_succ_last (p : Kernel V) (n : ℕ) :
    p.steps (n + 1) = (p.steps n).comp p := by
  rw [steps_succ, comp_steps rfl]

theorem Balanced.steps {p : Kernel V} {d : V → ℝ}
    (hp : p.Balanced d) (n : ℕ) : (p.steps n).Balanced d := by
  induction n with
  | zero =>
    intro x y
    by_cases e : x = y
    · subst y; rfl
    · simp [e, Ne.symm e]
  | succ n ih => exact hp.comp ih (comp_steps rfl n)

/-- Lazification by an independent fair coin. -/
def hold (p : Kernel V) : Kernel V where
  entry x y := (idle V x y + p x y) / 2
  nonneg x y :=
    div_nonneg (add_nonneg ((idle V).nonneg _ _) (p.nonneg _ _)) (by norm_num)
  row x := by
    rw [← sum_div, sum_add_distrib, (idle V).row, p.row]
    norm_num

theorem hold_apply (p : Kernel V) (x y : V) :
    p.hold x y = (idle V x y + p x y) / 2 := rfl

theorem hold_act (p : Kernel V) (f : V → ℝ) (x : V) :
    p.hold.act f x = (f x + p.act f x) / 2 := by
  simp only [act, hold_apply, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  simp

theorem comp_hold (p : Kernel V) : p.comp p.hold = p.hold.comp p := by
  apply ext
  intro x y
  simp only [comp_apply, hold_apply, mul_div_assoc', div_mul_eq_mul_div, mul_add,
    add_mul, ← sum_div, sum_add_distrib]
  simp

theorem Balanced.hold {p : Kernel V} {d : V → ℝ} (hp : p.Balanced d) :
    p.hold.Balanced d := by
  intro x y
  by_cases e : x = y
  · subst y; rfl
  · simp only [hold_apply, idle_apply, ite_eq_right e, ite_eq_right (Ne.symm e), zero_add,
      mul_div_assoc', hp x y]

end Kernel

/-- Symmetric edge weights. Each row has positive weight. -/
structure Chain (V : Type*) [Fintype V] where
  w : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  row_pos : ∀ x, 0 < ∑ y, w x y

namespace Chain

variable {V : Type*} [Fintype V] (g : Chain V)

def degree (x : V) : ℝ := ∑ y, g.w x y

def vol (S : Finset V) : ℝ := ∑ x ∈ S, g.degree x

def pi (x : V) : ℝ := g.degree x / g.vol univ

theorem degree_pos (x : V) : 0 < g.degree x := g.row_pos x

theorem degree_nonneg (x : V) : 0 ≤ g.degree x := (g.degree_pos x).le

theorem vol_mono {S T : Finset V} (h : S ⊆ T) : g.vol S ≤ g.vol T :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => g.degree_nonneg x

theorem degree_le_vol (x : V) : g.degree x ≤ g.vol univ :=
  single_le_sum (f := g.degree) (fun y _ => g.degree_nonneg y) (mem_univ x)

theorem vol_pos (x : V) : 0 < g.vol univ :=
  (g.degree_pos x).trans_le (g.degree_le_vol x)

theorem pi_pos (x : V) : 0 < g.pi x :=
  div_pos (g.degree_pos x) (g.vol_pos x)

theorem sum_pi (x : V) : ∑ y, g.pi y = 1 := by
  simp only [pi, ← sum_div]
  exact div_self (g.vol_pos x).ne'

/-- Ordinary transition. -/
def Q : Kernel V where
  entry x y := g.w x y / g.degree x
  nonneg x y := div_nonneg (g.nonneg x y) (g.degree_nonneg x)
  row x := by
    rw [← sum_div]
    exact div_self (g.degree_pos x).ne'

theorem Q_apply (x y : V) : g.Q x y = g.w x y / g.degree x := rfl

theorem degree_Q (x y : V) : g.degree x * g.Q x y = g.w x y := by
  rw [Q_apply, mul_div_cancel₀ _ (g.degree_pos x).ne']

theorem Q_balanced : g.Q.Balanced g.degree :=
  fun x y => by rw [g.degree_Q, g.degree_Q, g.symm]

variable [DecidableEq V]

/-- Expansion in terms of the smaller volume. One orientation of each
crossing edge is counted. -/
def Conductance (φ : ℝ) : Prop :=
  ∀ S : Finset V, φ * min (g.vol S) (g.vol Sᶜ) ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, g.w x y

/-- Lazy transition. -/
def P : Kernel V := g.Q.hold

def lazyWalk (n : ℕ) : Kernel V := g.P.steps n

/-- One ordinary step and then n lazy steps. -/
def walk (n : ℕ) : Kernel V := g.Q.comp (g.lazyWalk n)

theorem lazyWalk_balanced (n : ℕ) : (g.lazyWalk n).Balanced g.degree :=
  g.Q_balanced.hold.steps n

theorem walk_comm (n : ℕ) : g.walk n = (g.lazyWalk n).comp g.Q :=
  Kernel.comp_steps g.Q.comp_hold n

theorem walk_balanced (n : ℕ) : (g.walk n).Balanced g.degree :=
  g.Q_balanced.comp (g.lazyWalk_balanced n) (g.walk_comm n)

end Chain
end
end LargeTransversals.Upper.Mix

end

section

/-!
# Weighted medians and summing finite cuts

The layer-cake argument is an induction on the positive support. At each
step subtract the smallest positive value on this support. The variation
decreases by exactly twice that value times the boundary weight.
-/

namespace LargeTransversals.Upper.Mix.Chain

open Finset
noncomputable section

variable {V : Type*} [Fintype V] (g : Chain V)

def mass (u : V → ℝ) : ℝ := ∑ x, g.degree x * u x

def variation (u : V → ℝ) : ℝ := ∑ x, ∑ y, g.w x y * |u x - u y|

variable [DecidableEq V]

theorem vol_compl (s : Finset V) : g.vol s + g.vol sᶜ = g.vol univ :=
  sum_add_sum_compl s g.degree

/-- Both strict half-lines through this median have at most half the total
weight. The all-empty case does not need a separate assumption. -/
theorem median (f : V → ℝ) :
    ∃ a : ℝ, 2 * g.vol (univ.filter (fun x => f x < a)) ≤ g.vol univ ∧
      2 * g.vol (univ.filter (fun x => a < f x)) ≤ g.vol univ := by
  by_cases h : (univ : Finset V).Nonempty
  · let t : V → Finset V := fun x => univ.filter (fun y => f y ≤ f x)
    let s := univ.filter (fun x => g.vol univ ≤ 2 * g.vol (t x))
    have sn : s.Nonempty := by
      obtain ⟨v, hv, hm⟩ := exists_max_image univ f h
      have ev : t v = univ := filter_eq_self.mpr hm
      refine ⟨v, mem_filter.mpr ⟨hv, ?_⟩⟩
      rw [ev]
      linarith [g.vol_pos v]
    obtain ⟨x, hx, hx'⟩ := exists_min_image s f sn
    refine ⟨f x, ?_, ?_⟩
    · let l := univ.filter (fun y => f y < f x)
      change 2 * g.vol l ≤ _
      by_contra! large
      have ln : l.Nonempty := by
        by_contra empty
        rw [not_nonempty_iff_eq_empty.mp empty, (show g.vol ∅ = 0 by simp [vol])] at large
        linarith [g.vol_pos x]
      obtain ⟨y, hy, hm⟩ := exists_max_image l f ln
      have sub : l ⊆ t y :=
        fun z hz => mem_filter.mpr ⟨mem_univ _, hm z hz⟩
      have hy' : y ∈ s := mem_filter.mpr ⟨mem_univ _, by linarith [g.vol_mono sub]⟩
      exact (not_lt_of_ge (hx' y hy')) (mem_filter.mp hy).2
    · have e : univ.filter (fun y => f x < f y) = (t x)ᶜ := by
        ext y
        simp [t]
      rw [e]
      linarith [g.vol_compl (t x), (mem_filter.mp hx).2]
  · have e := not_nonempty_iff_eq_empty.mp h
    exact ⟨0, by simp [vol, e], by simp [vol, e]⟩

private def boundary (s : Finset V) (x y : V) : ℝ :=
  if x ∈ s then if y ∈ sᶜ then g.w x y else 0 else 0

private theorem sum_boundary (s : Finset V) :
    ∑ x, ∑ y, g.boundary s x y = ∑ x ∈ s, ∑ y ∈ sᶜ, g.w x y := by
  have row (x : V) :
      ∑ y, g.boundary s x y = if x ∈ s then ∑ y ∈ sᶜ, g.w x y else 0 := by
    by_cases h : x ∈ s
    · simp only [boundary, ite_eq_left h, sum_ite_mem, univ_inter]
    · simp [boundary, h]
  simp only [row, sum_ite_mem, univ_inter]

private def peel (s : Finset V) (a : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  if x ∈ s then f x - a else 0

private theorem peel_mass {s : Finset V} {f : V → ℝ} (a : ℝ)
    (out : ∀ x, x ∉ s → f x = 0) :
    g.mass f = g.mass (peel s a f) + g.vol s * a := by
  have e (x : V) : g.degree x * f x =
      g.degree x * peel s a f x + (if x ∈ s then g.degree x else 0) * a := by
    by_cases h : x ∈ s
    · simp only [peel, h, ↓reduceIte]; ring
    · simp [peel, h, out x h]
  unfold mass
  simp only [e, sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter, vol]

private theorem peel_variation {s : Finset V} {f : V → ℝ} (a : ℝ)
    (ha : 0 ≤ a) (inside : ∀ x ∈ s, a ≤ f x) (out : ∀ x, x ∉ s → f x = 0) :
    g.variation f = g.variation (peel s a f) +
      2 * (∑ x ∈ s, ∑ y ∈ sᶜ, g.w x y) * a := by
  have e (x y : V) : g.w x y * |f x - f y| =
      g.w x y * |peel s a f x - peel s a f y| +
      g.boundary s x y * a + g.boundary s y x * a := by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp [peel, boundary, hx, hy]
    · have ax := inside x hx
      simp [peel, boundary, hx, hy, out y hy, abs_of_nonneg (ha.trans ax),
        abs_of_nonneg (sub_nonneg.mpr ax)]
      ring
    · have ay := inside y hy
      simp [peel, boundary, hx, hy, out x hx, abs_of_nonneg (ha.trans ay),
        abs_of_nonpos (sub_nonpos.mpr ay), g.symm y x]
      ring
    · simp [peel, boundary, hx, hy, out x hx, out y hy]
  have rev : ∑ x, ∑ y, g.boundary s y x = ∑ x ∈ s, ∑ y ∈ sᶜ, g.w x y := by
    rw [sum_comm, sum_boundary]
  unfold variation
  simp only [e, sum_add_distrib, ← sum_mul, rev, sum_boundary]
  ring

/-- Coarea for a nonnegative function of small support, with both
orientations of every edge in the variation. -/
theorem coarea {φ : ℝ} (expansion : g.Conductance φ)
    (f : V → ℝ) (s : Finset V) (nn : ∀ x, 0 ≤ f x)
    (supp : ∀ x, x ∈ s ↔ 0 < f x) (half : 2 * g.vol s ≤ g.vol univ) :
    2 * φ * g.mass f ≤ g.variation f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    have out (x : V) (h : x ∉ s) : f x = 0 :=
      le_antisymm (le_of_not_gt (mt (supp x).mpr h)) (nn x)
    by_cases hs : s.Nonempty
    · obtain ⟨y, hy, hm⟩ := exists_min_image s f hs
      let u := peel s (f y) f
      let t := univ.filter (fun x => 0 < u x)
      have tu (x : V) : x ∈ t ↔ 0 < u x := by simp [t]
      have sub : t ⊆ s := by
        intro x hx
        by_contra e
        have hu := (tu x).mp hx
        simp [u, peel, e] at hu
      have strict : t ⊂ s := (ssubset_iff_of_subset sub).mpr
        ⟨y, hy, by simp [t, u, peel, hy]⟩
      have un (x : V) : 0 ≤ u x := by
        by_cases hx : x ∈ s
        · simpa only [u, peel, ite_eq_left hx] using sub_nonneg.mpr (hm x hx)
        · simp [u, peel, hx]
      have lower := ih t strict u un tu (by linarith [g.vol_mono sub])
      have cut := expansion s
      rw [min_eq_left (by linarith [g.vol_compl s] : g.vol s ≤ g.vol sᶜ)] at cut
      rw [g.peel_mass (f y) out, g.peel_variation (f y) (nn y) hm out]
      change 2 * φ * (g.mass u + _) ≤ g.variation u + _
      linarith [mul_le_mul_of_nonneg_right cut (nn y)]
    · have z (x : V) : f x = 0 := out x fun h => hs ⟨x, h⟩
      simp [mass, variation, z]

end
end LargeTransversals.Upper.Mix.Chain

end

section

/-!
# A Poincaré inequality and contraction for a lazy finite walk

Both orientations are counted in the energy. Young's inequality on each
edge replaces a square root estimate. The loss in squared norm under the
lazy walk is at least a quarter of the energy.
-/

namespace LargeTransversals.Upper.Mix.Chain

open Finset
noncomputable section

variable {V : Type*} [Fintype V] (g : Chain V)

def normSq (f : V → ℝ) : ℝ := g.mass fun x => (f x)^2

def energy (f : V → ℝ) : ℝ := ∑ x, ∑ y, g.w x y * (f x - f y)^2

theorem normSq_nonneg (f : V → ℝ) : 0 ≤ g.normSq f :=
  sum_nonneg fun x _ => mul_nonneg (g.degree_nonneg x) (sq_nonneg _)

theorem le_normSq (f : V → ℝ) (x : V) :
    g.degree x * (f x)^2 ≤ g.normSq f :=
  single_le_sum (f := fun y => g.degree y * (f y)^2)
    (fun y _ => mul_nonneg (g.degree_nonneg y) (sq_nonneg _)) (mem_univ x)

theorem sum_fst (f : V → ℝ) :
    (∑ x, ∑ y, g.w x y * f x) = g.mass f := by
  simp only [← sum_mul, mass, degree]

theorem sum_snd (f : V → ℝ) :
    (∑ x, ∑ y, g.w x y * f y) = g.mass f := by
  rw [sum_comm, ← g.sum_fst f]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [g.symm x y]

private theorem young (a b φ : ℝ) :
    φ * |a^2 - b^2| ≤ (a-b)^2 + (φ^2 / 2) * (a^2 + b^2) := by
  rcases le_total 0 (a^2 - b^2) with pos | neg
  · rw [abs_of_nonneg pos]
    linarith [sq_nonneg (2*(a-b) - φ*(a+b)), sq_nonneg (φ*(a-b))]
  · rw [abs_of_nonpos neg]
    linarith [sq_nonneg (2*(a-b) + φ*(a+b)), sq_nonneg (φ*(a-b))]

private theorem variation_sq_le (f : V → ℝ) (φ : ℝ) :
    φ * g.variation (fun x => (f x)^2) ≤ g.energy f + φ^2 * g.normSq f := by
  have le (x y : V) :
      φ * (g.w x y * |(f x)^2 - (f y)^2|) ≤
        g.w x y * (f x - f y)^2 +
        (φ^2/2) * (g.w x y * (f x)^2) + (φ^2/2) * (g.w x y * (f y)^2) := by
    linarith [mul_le_mul_of_nonneg_left (young (f x) (f y) φ) (g.nonneg x y)]
  calc
    _ ≤ ∑ x, ∑ y, (g.w x y * (f x - f y)^2 +
          (φ^2/2) * (g.w x y * (f x)^2) + (φ^2/2) * (g.w x y * (f y)^2)) := by
      simp only [variation, mul_sum]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => le x y
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, g.sum_fst (fun x => (f x)^2),
        g.sum_snd (fun x => (f x)^2), energy, normSq]
      ring

private theorem split_squares (b c : ℝ) :
    (max b 0 - max c 0)^2 + (max (-b) 0 - max (-c) 0)^2 ≤ (b-c)^2 := by
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · simp [max_eq_left hb, max_eq_left hc, max_eq_right (neg_nonpos.mpr hb),
      max_eq_right (neg_nonpos.mpr hc)]
  · rw [max_eq_left hb, max_eq_right hc, max_eq_right (neg_nonpos.mpr hb),
      max_eq_left (neg_nonneg.mpr hc)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hb hc]
  · rw [max_eq_right hb, max_eq_left hc, max_eq_left (neg_nonneg.mpr hb),
      max_eq_right (neg_nonpos.mpr hc)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hb hc]
  · rw [max_eq_right hb, max_eq_right hc, max_eq_left (neg_nonneg.mpr hb),
      max_eq_left (neg_nonneg.mpr hc)]
    exact le_of_eq (by ring)

theorem split_energy_le (f : V → ℝ) (a : ℝ) :
    g.energy (fun x => max (f x - a) 0) + g.energy (fun x => max (a - f x) 0) ≤
      g.energy f := by
  unfold energy
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (g.nonneg x y)
  have h := split_squares (f x - a) (f y - a)
  rwa [neg_sub, neg_sub, sub_sub_sub_cancel_right] at h

theorem normSq_split (f : V → ℝ) (a : ℝ) :
    g.normSq (fun x => max (f x - a) 0) + g.normSq (fun x => max (a - f x) 0) =
      g.normSq f - (2 * a) * g.mass f + g.vol univ * a^2 := by
  simp only [normSq, mass, vol, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rcases le_total (f x) a with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
    ring

variable [DecidableEq V]

theorem gap_half {φ : ℝ} (hφ : 0 ≤ φ) (expansion : g.Conductance φ)
    (f : V → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : 2 * g.vol (univ.filter (fun x => 0 < f x)) ≤ g.vol univ) :
    φ^2 * g.normSq f ≤ g.energy f := by
  have co := g.coarea expansion (fun x => (f x)^2) _
    (fun x => sq_nonneg (f x)) (fun x => by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hx => pow_pos hx _, fun hx =>
        (hn x).lt_of_ne fun e => by simp [← e] at hx⟩) hs
  change 2 * φ * g.normSq f ≤ _ at co
  linarith [mul_le_mul_of_nonneg_left co hφ, g.variation_sq_le f φ]

/-- Cheeger inequality in the weighted space. -/
theorem gap {φ : ℝ} (hφ : 0 ≤ φ) (expansion : g.Conductance φ)
    (f : V → ℝ) (hz : g.mass f = 0) :
    φ^2 * g.normSq f ≤ g.energy f := by
  obtain ⟨a, hl, hr⟩ := g.median f
  have hp := g.gap_half hφ expansion (fun x => max (f x - a) 0)
    (fun x => le_max_right _ _) (by simpa [lt_max_iff] using hr)
  have hn := g.gap_half hφ expansion (fun x => max (a - f x) 0)
    (fun x => le_max_right _ _) (by simpa [lt_max_iff] using hl)
  have sum := (add_le_add hp hn).trans (g.split_energy_le f a)
  rw [← mul_add, g.normSq_split, hz, mul_zero, sub_zero] at sum
  have nn : 0 ≤ g.vol univ := sum_nonneg fun x _ => g.degree_nonneg x
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg nn (sq_nonneg a))) (sq_nonneg φ)) sum

end
end LargeTransversals.Upper.Mix.Chain

end

section

/-!
# Iteration of the squared-norm contraction
-/

namespace LargeTransversals.Upper.Mix.Chain

open Finset
noncomputable section

variable {V : Type*} [Fintype V] (g : Chain V)

theorem degree_Q_act (f : V → ℝ) (x : V) :
    g.degree x * g.Q.act f x = ∑ y, g.w x y * f y := by
  simp only [Kernel.act, mul_sum, ← mul_assoc, degree_Q]

private theorem row_energy (f : V → ℝ) (x : V) :
    (∑ y, g.w x y * (f x - f y)^2) =
      g.degree x * (f x)^2 + g.degree x * g.Q.act (fun y => (f y)^2) x -
      2 * f x * (g.degree x * g.Q.act f x) := by
  rw [degree_Q_act, degree_Q_act]
  unfold degree
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq V]

private theorem row_loss (f : V → ℝ) (x : V) :
    4 * (g.degree x * (g.P.act f x)^2) + (∑ y, g.w x y * (f x - f y)^2) ≤
      2 * (g.degree x * (f x)^2) + 2 * (g.degree x * g.Q.act (fun y => (f y)^2) x) := by
  rw [P, Kernel.hold_act, g.row_energy]
  linarith [mul_le_mul_of_nonneg_left (g.Q.act_sq_le f x) (g.degree_nonneg x)]

/-- Loss in one step, with no eigenvalue theorem. -/
theorem lazy_loss (f : V → ℝ) :
    4 * g.normSq (g.P.act f) + g.energy f ≤ 4 * g.normSq f := by
  have h := sum_le_sum (s := univ) (fun x _ => g.row_loss f x)
  simp only [sum_add_distrib, ← mul_sum, g.Q_balanced.act_sum] at h
  unfold normSq mass energy
  linarith

theorem contraction {φ : ℝ} (hφ : 0 ≤ φ) (expansion : g.Conductance φ)
    (f : V → ℝ) (hz : g.mass f = 0) :
    g.normSq (g.P.act f) ≤ (1 - φ^2/4) * g.normSq f := by
  linarith [g.gap hφ expansion f hz, g.lazy_loss f]

theorem rate_nonneg {φ : ℝ} (hφ : 0 ≤ φ) (le : φ ≤ 1) :
    0 ≤ 1 - φ^2/4 := by nlinarith

theorem contraction_iter {φ : ℝ} (hφ : 0 ≤ φ) (le : φ ≤ 1)
    (expansion : g.Conductance φ) (f : V → ℝ) (hz : g.mass f = 0) (t : ℕ) :
    g.normSq ((g.lazyWalk t).act f) ≤ (1 - φ^2/4)^t * g.normSq f := by
  induction t with
  | zero => simp [lazyWalk]
  | succ n ih =>
    have zero : g.mass ((g.lazyWalk n).act f) = 0 :=
      ((g.lazyWalk_balanced n).act_sum f).trans hz
    have loss := g.contraction hφ expansion _ zero
    change g.normSq ((g.P.comp (g.lazyWalk n)).act f) ≤ _
    rw [Kernel.comp_act, pow_succ', mul_assoc]
    exact loss.trans (mul_le_mul_of_nonneg_left ih (rate_nonneg hφ le))

/-- A convenient integer bound for the geometric error. -/
private theorem bernoulli_product {a : ℝ} (le : a ≤ 1) (n : ℕ) :
    (1 - a)^n * (1 + n * a) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_add, Nat.cast_one]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr le) _)) ih
    linarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg a)]

theorem geometric_error {φ : ℝ} (hφ : 0 ≤ φ) (le : φ ≤ 1)
    {B t L : ℕ} (block : 4 ≤ (B : ℝ) * φ^2) (time : B * L ≤ t) :
    (1 - φ^2/4)^t * 2^L ≤ 1 := by
  have nn := rate_nonneg hφ le
  have small : 1 - φ^2/4 ≤ 1 := by linarith [sq_nonneg φ]
  have step : (1 - φ^2/4)^B * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ 1 + B * (φ^2/4))
      (pow_nonneg nn B)).trans (bernoulli_product (by linarith) B)
  calc
    _ ≤ (1 - φ^2/4)^(B*L) * 2^L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one nn small time) (by positivity)
    _ = ((1 - φ^2/4)^B * 2)^L := by rw [pow_mul, mul_pow]
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (pow_nonneg nn _) (by norm_num)) step

end
end LargeTransversals.Upper.Mix.Chain

end

section

/-!
# Pointwise mixing

If the smallest stationary mass is at least 2⁻ᴸ, then B(2L+2) lazy
steps suffice, where B is any integer at least 4 divided by the square
of the conductance. The estimate also holds with an initial ordinary
step, which will force a connection to leave its starting point.
-/

namespace LargeTransversals.Upper.Mix.Chain

open Finset
noncomputable section

variable {V : Type*} [Fintype V] (g : Chain V)

theorem vol_pi (y : V) : g.vol univ * g.pi y = g.degree y := by
  rw [pi, mul_div_cancel₀ _ (g.vol_pos y).ne']

private theorem scale_square {L : ℕ}
    (small : ∀ x, g.vol univ ≤ 2^L * g.degree x) (x y : V) :
    g.degree y ≤ 2^(2*L+2) * (g.degree x * (g.pi y / 2)^2) := by
  have h := mul_le_mul (small x) (small y) (g.vol_pos y).le
    ((g.vol_pos x).le.trans (small x))
  refine le_of_mul_le_mul_right ?_ (g.degree_pos y)
  calc
    g.degree y * g.degree y = g.vol univ * g.vol univ * (g.pi y)^2 := by
      rw [← sq, ← sq, ← mul_pow, vol_pi]
    _ ≤ (2^L * g.degree x) * (2^L * g.degree y) * (g.pi y)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [pow_add, mul_comm 2 L, pow_mul]; ring

variable [DecidableEq V]

/-- The centered indicator of a final state. -/
def centered (y x : V) : ℝ := (if x = y then 1 else 0) - g.pi y

theorem mass_centered (y : V) : g.mass (g.centered y) = 0 := by
  have e := g.vol_pi y
  unfold vol at e
  simp only [mass, centered, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    ← sum_mul, e]
  simp

theorem norm_centered (y : V) : g.normSq (g.centered y) ≤ g.degree y := by
  have e (x : V) : g.degree x * (g.centered y x)^2 =
      (if x = y then g.degree y * (1 - 2 * g.pi y) else 0) +
        g.degree x * (g.pi y)^2 := by
    by_cases eq : x = y
    · subst x; simp [centered]; ring
    · simp [centered, eq]
  unfold normSq mass
  simp only [e, sum_add_distrib, ← sum_mul]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  change g.degree y * (1 - 2 * g.pi y) + g.vol univ * (g.pi y)^2 ≤ _
  linarith [congrArg (fun r => r * g.pi y) (g.vol_pi y),
    mul_nonneg (g.degree_nonneg y) (g.pi_pos y).le]

theorem act_centered (p : Kernel V) (x y : V) :
    p.act (g.centered y) x = p x y - g.pi y := by
  unfold centered
  rw [Kernel.act_sub, Kernel.act_const]
  simp [Kernel.act]

theorem mix {φ : ℝ} (hφ : 0 < φ) (le : φ ≤ 1) (expansion : g.Conductance φ)
    {B L t : ℕ} (block : 4 ≤ (B : ℝ) * φ^2)
    (small : ∀ x, g.vol univ ≤ 2^L * g.degree x) (time : B * (2*L+2) ≤ t)
    (x y : V) :
    g.pi y / 2 ≤ g.lazyWalk t x y ∧ g.lazyWalk t x y ≤ 3 * g.pi y / 2 := by
  have rate := rate_nonneg hφ.le le
  have sq : (g.lazyWalk t x y - g.pi y)^2 ≤ (g.pi y / 2)^2 := by
    refine le_of_mul_le_mul_left ?_ (g.degree_pos x)
    rw [← g.act_centered]
    calc
      _ ≤ g.normSq ((g.lazyWalk t).act (g.centered y)) := g.le_normSq _ x
      _ ≤ (1 - φ^2/4)^t * g.normSq (g.centered y) :=
        g.contraction_iter hφ.le le expansion _ (g.mass_centered y) t
      _ ≤ (1 - φ^2/4)^t * (2^(2*L+2) * (g.degree x * (g.pi y / 2)^2)) :=
        mul_le_mul_of_nonneg_left ((g.norm_centered y).trans (g.scale_square small x y))
          (pow_nonneg rate t)
      _ ≤ g.degree x * (g.pi y / 2)^2 := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left
          (mul_nonneg (g.degree_nonneg x) (sq_nonneg _)) (geometric_error hφ.le le block time)
  have ab : |g.lazyWalk t x y - g.pi y| ≤ g.pi y / 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by linarith [g.pi_pos y])).mp (by rwa [sq_abs])
  obtain ⟨l, r⟩ := abs_le.mp ab
  constructor <;> linarith

theorem mix_walk {φ : ℝ} (hφ : 0 < φ) (le : φ ≤ 1) (expansion : g.Conductance φ)
    {B L t : ℕ} (block : 4 ≤ (B : ℝ) * φ^2)
    (small : ∀ x, g.vol univ ≤ 2^L * g.degree x) (time : B * (2*L+2) ≤ t)
    (x y : V) :
    g.pi y / 2 ≤ g.walk t x y ∧ g.walk t x y ≤ 3 * g.pi y / 2 := by
  have est (z : V) := g.mix hφ le expansion block small time z y
  change g.pi y / 2 ≤ g.Q.act (fun z => g.lazyWalk t z y) x ∧
    g.Q.act (fun z => g.lazyWalk t z y) x ≤ 3 * g.pi y / 2
  constructor
  · exact (g.Q.act_const (g.pi y / 2) x).ge.trans (g.Q.act_mono (fun z => (est z).1) x)
  · exact (g.Q.act_mono (fun z => (est z).2) x).trans
      (g.Q.act_const (3 * g.pi y / 2) x).le

end
end LargeTransversals.Upper.Mix.Chain

end

section

/-!
# Joining two finite walk laws

Sample a common terminal state from the stationary law and, conditionally
on this state, independently run the two halves. The terminal lower bound
by half the stationary mass makes the two marginal densities at most two
times their unconditioned counterparts. Everything here is a finite sum.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

/-- The auxiliary sample may record more than a vertex walk. For example
it may record the actual parallel edges taken. -/
structure Bridge (V Ω : Type*) [Fintype V] [Fintype Ω] where
  pi : V → ℝ
  positive : ∀ y, 0 < pi y
  total : ∀ _x : V, ∑ y, pi y = 1
  weight : V → Ω → ℝ
  nonneg : ∀ x r, 0 ≤ weight x r
  finish : V → Ω → V
  p : Kernel V
  ending : ∀ x (f : V → ℝ),
    ∑ r, weight x r * f (finish x r) = p.act f x
  lower : ∀ x y, pi y / 2 ≤ p x y

namespace Bridge

variable {V Ω : Type*} [Fintype V] [Fintype Ω] (b : Bridge V Ω)

theorem p_pos (x y : V) : 0 < b.p x y :=
  lt_of_lt_of_le (half_pos (b.positive y)) (b.lower x y)

theorem weight_total (x : V) : ∑ r, b.weight x r = 1 := by
  simpa only [mul_one, Kernel.act_const] using b.ending x (fun _ => 1)

variable [DecidableEq V]

/-- Conditional density of a half given its terminal state. -/
def cond (x y : V) (r : Ω) : ℝ :=
  if b.finish x r = y then b.weight x r / b.p x y else 0

theorem cond_nonneg (x y : V) (r : Ω) : 0 ≤ b.cond x y r := by
  unfold cond
  split
  · exact div_nonneg (b.nonneg _ _) (b.p_pos _ _).le
  · exact le_rfl

theorem cond_total (x y : V) : ∑ r, b.cond x y r = 1 := by
  have h := b.ending x (fun z => if z = y then 1 else 0)
  simp [Kernel.act] at h
  calc
    _ = (∑ r, if b.finish x r = y then b.weight x r else 0) / b.p x y := by
      rw [sum_div]
      exact sum_congr rfl fun r _ => by by_cases e : b.finish x r = y <;> simp [cond, e]
    _ = 1 := by rw [h, div_self (b.p_pos x y).ne']

/-- Finite joint density on pairs of half-walk samples. -/
def joint (x z : V) (a : Ω × Ω) : ℝ :=
  ∑ y, b.pi y * b.cond x y a.1 * b.cond z y a.2

theorem joint_nonneg (x z : V) (a : Ω × Ω) : 0 ≤ b.joint x z a :=
  sum_nonneg fun y _ => mul_nonneg
    (mul_nonneg (b.positive y).le (b.cond_nonneg _ _ _)) (b.cond_nonneg _ _ _)

theorem joint_symm (x z : V) (r s : Ω) : b.joint x z (r,s) = b.joint z x (s,r) :=
  sum_congr rfl fun _ _ => by dsimp; ring

theorem joint_spec {x z : V} {a : Ω × Ω} (pos : 0 < b.joint x z a) :
    b.finish x a.1 = b.finish z a.2 ∧ 0 < b.weight x a.1 ∧ 0 < b.weight z a.2 := by
  have helper (u v : V) (r s : Ω) (hp : 0 < b.joint u v (r,s)) :
      b.finish u r = b.finish v s ∧ 0 < b.weight u r := by
    constructor
    · by_contra hn
      apply hp.not_ge
      unfold joint
      apply sum_nonpos
      intro y _
      by_cases e : b.finish u r = y
      · have h' : b.finish v s ≠ y := fun he => hn (e.trans he.symm)
        simp [cond, h']
      · simp [cond, e]
    · by_contra! hn
      have e := le_antisymm hn (b.nonneg _ _)
      simp [joint, cond, e] at hp
  obtain ⟨r,s⟩ := a
  exact ⟨(helper x z r s pos).1, (helper x z r s pos).2,
    (helper z x s r (by rwa [← b.joint_symm])).2⟩

theorem joint_fst (x z : V) (r : Ω) :
    ∑ s, b.joint x z (r,s) = ∑ y, b.pi y * b.cond x y r := by
  unfold joint
  rw [sum_comm]
  simp only [← mul_sum, cond_total, mul_one]

theorem joint_total (x z : V) : ∑ a, b.joint x z a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint_fst]
  rw [sum_comm]
  simp only [← mul_sum, cond_total, mul_one]
  exact b.total x

theorem marginal (x z : V) (r : Ω) : ∑ s, b.joint x z (r,s) ≤ 2 * b.weight x r := by
  rw [joint_fst]
  have eq : ∑ y, b.pi y * b.cond x y r =
      b.pi (b.finish x r) * (b.weight x r / b.p x (b.finish x r)) := by
    simp [cond]
  rw [eq, mul_div_assoc', div_le_iff₀ (b.p_pos _ _)]
  linarith [mul_le_mul_of_nonneg_right (b.lower x (b.finish x r)) (b.nonneg x r)]

theorem marginal_expect (x z : V) (f : Ω → ℝ) (fn : ∀ r, 0 ≤ f r) :
    ∑ r, ∑ s, b.joint x z (r,s) * f r ≤ 2 * ∑ r, b.weight x r * f r := by
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b.marginal x z r) (fn r)

/-- Union bound for a bad event charged to nonnegative costs of the two
halves. Either cost may count repeated visits. -/
theorem bad_bound (x z : V) (bad : Ω × Ω → Prop) [DecidablePred bad]
    (f h : Ω → ℝ) (fn : ∀ r, 0 ≤ f r) (hn : ∀ s, 0 ≤ h s)
    (pay : ∀ r s, 0 < b.joint x z (r,s) → bad (r,s) → 1 ≤ f r + h s) :
    (∑ a, if bad a then b.joint x z a else 0) ≤
      2 * ((∑ r, b.weight x r * f r) + ∑ s, b.weight z s * h s) := by
  rw [Fintype.sum_prod_type, mul_add]
  calc
    _ ≤ ∑ r, ∑ s, (b.joint x z (r,s) * f r + b.joint x z (r,s) * h s) := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro s _
      rw [← mul_add]
      have nn := b.joint_nonneg x z (r,s)
      split
      · rename_i e
        rcases nn.eq_or_lt with zero | pos
        · simp [← zero]
        · exact le_mul_of_one_le_right nn (pay r s pos e)
      · exact mul_nonneg nn (add_nonneg (fn r) (hn s))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      refine add_le_add (b.marginal_expect x z f fn) ?_
      rw [sum_comm]
      simpa only [b.joint_symm z x] using b.marginal_expect z x h hn

end Bridge
end
end LargeTransversals.Upper.Mix

end

section

/-!
# Walk samples with labelled transitions

A label has a prescribed destination. Different labels may have identical
initial and final states. This records parallel edges separately and lets
a test assign a cost to an individual edge, even when its endpoints are
also joined by other edges. We use all functions from Fin n to the label
type as the sample space, assigning zero weight to impossible histories.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

/-- A finite transition kernel with the outcomes of each transition
retained as individual labels. -/
structure Sampler (V E : Type*) [Fintype V] [Fintype E] where
  dest : E → V
  weight : V → E → ℝ
  nonneg : ∀ x e, 0 ≤ weight x e
  p : Kernel V
  mean : ∀ x (f : V → ℝ), ∑ e, weight x e * f (dest e) = p.act f x

namespace Sampler

variable {V E : Type*} [Fintype V] [Fintype E] (s : Sampler V E)

def ordinary (p : Kernel V) : Sampler V V where
  dest := id
  weight := p.entry
  nonneg := p.nonneg
  p := p
  mean _ _ := rfl

def trace : (n : ℕ) → V → (Fin n → E) → ℝ
  | 0, _, _ => 1
  | n+1, x, r => s.weight x (r 0) * trace n (s.dest (r 0)) (Fin.tail r)

def finish : (n : ℕ) → V → (Fin n → E) → V
  | 0, x, _ => x
  | n+1, _, r => finish n (s.dest (r 0)) (Fin.tail r)

/-- A sequence of labels travels from its initial to its final state
using only transitions of positive weight. -/
def Valid : V → List E → V → Prop
  | x, [], y => x = y
  | x, e :: r, y => 0 < s.weight x e ∧ Valid (s.dest e) r y

theorem trace_cons (n : ℕ) (x : V) (e : E) (r : Fin n → E) :
    s.trace (n+1) x (Fin.cons e r) = s.weight x e * s.trace n (s.dest e) r := by
  simp only [trace, Fin.cons_zero, Fin.tail_cons]

theorem finish_cons (n : ℕ) (x : V) (e : E) (r : Fin n → E) :
    s.finish (n+1) x (Fin.cons e r) = s.finish n (s.dest e) r := by
  simp only [finish, Fin.cons_zero, Fin.tail_cons]

theorem trace_nonneg (n : ℕ) (x : V) (r : Fin n → E) : 0 ≤ s.trace n x r := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (s.nonneg _ _) (ih _ _)

theorem valid_trace {n : ℕ} {x : V} {r : Fin n → E} (pos : 0 < s.trace n x r) :
    s.Valid x (List.ofFn r) (s.finish n x r) := by
  induction n generalizing x with
  | zero => simp [Valid, finish]
  | succ n ih =>
    rw [trace] at pos
    rw [List.ofFn_succ, Valid, finish]
    exact ⟨pos_of_mul_pos_left pos (s.trace_nonneg _ _ _),
      ih (pos_of_mul_pos_right pos (s.nonneg _ _))⟩

private theorem sum_cons (n : ℕ) (f : (Fin (n+1) → E) → ℝ) :
    ∑ r, f r = ∑ e, ∑ r : Fin n → E, f (Fin.cons e r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp f, Fintype.sum_prod_type]
  rfl

variable [DecidableEq V]

/-- Test-function version of the final-state distribution. -/
theorem trace_expect (n : ℕ) (x : V) (f : V → ℝ) :
    ∑ r, s.trace n x r * f (s.finish n x r) = (s.p.steps n).act f x := by
  induction n generalizing x with
  | zero => simp [trace, finish]
  | succ n ih =>
    rw [sum_cons, Kernel.steps_succ, Kernel.comp_act, ← s.mean]
    exact sum_congr rfl fun e _ => by
      simp only [trace_cons, finish_cons, mul_assoc, ← mul_sum, ih]

theorem trace_total (n : ℕ) (x : V) : ∑ r, s.trace n x r = 1 := by
  simpa only [mul_one, Kernel.act_const] using s.trace_expect n x (fun _ => 1)

def oneCost (f : E → ℝ) (x : V) : ℝ := ∑ e, s.weight x e * f e

/-- Expected total cost of labels, with multiplicity, along n steps. -/
theorem trace_cost (n : ℕ) (x : V) (f : E → ℝ) :
    ∑ r, s.trace n x r * ((List.ofFn r).map f).sum =
      ∑ i ∈ range n, (s.p.steps i).act (s.oneCost f) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_cons, sum_range_succ', Kernel.steps_zero, Kernel.idle_act, add_comm _ (s.oneCost f x)]
    have e (a : E) :
        ∑ r : Fin n → E, s.trace (n+1) x (Fin.cons a r) *
          ((List.ofFn (Fin.cons a r)).map f).sum =
        s.weight x a * f a +
          ∑ i ∈ range n, s.weight x a * (s.p.steps i).act (s.oneCost f) (s.dest a) := by
      simp only [trace_cons, List.ofFn_cons, List.map_cons, List.sum_cons, mul_add,
        sum_add_distrib, mul_assoc]
      rw [← mul_sum, ← sum_mul, s.trace_total, one_mul, ← mul_sum, ih, mul_sum]
    simp only [e, sum_add_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [Kernel.steps_succ, Kernel.comp_act, ← s.mean]

end Sampler
end
end LargeTransversals.Upper.Mix

end

section

/-!
# An ordinary step followed by lazy steps

The initial step is stored separately. Thus every element of the interior
list, including its first one, occurs at a positive time.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

abbrev Half (V : Type*) (t : ℕ) := V × (Fin t → V)

variable {V : Type*} {t : ℕ}

/-- The list of visited states, excluding time zero. -/
def states (r : Half V t) : List V := r.1 :: List.ofFn r.2

@[simp] theorem length_states (r : Half V t) : (states r).length = t + 1 := by
  simp [states]

def cost (f : V → ℝ) (r : Half V t) : ℝ := ((states r).map f).sum

namespace Chain

variable [Fintype V] [DecidableEq V] (g : Chain V)

def halfWeight (t : ℕ) (x : V) (r : Half V t) : ℝ :=
  g.Q x r.1 * (Sampler.ordinary g.P).trace t r.1 r.2

def halfEnd (t : ℕ) (_x : V) (r : Half V t) : V :=
  (Sampler.ordinary g.P).finish t r.1 r.2

theorem half_nonneg (t : ℕ) (x : V) (r : Half V t) : 0 ≤ g.halfWeight t x r :=
  mul_nonneg (g.Q.nonneg _ _) ((Sampler.ordinary g.P).trace_nonneg _ _ _)

theorem half_expect (t : ℕ) (x : V) (f : V → ℝ) :
    ∑ r, g.halfWeight t x r * f (g.halfEnd t x r) = (g.walk t).act f x := by
  rw [Fintype.sum_prod_type, walk, Kernel.comp_act]
  simp only [halfWeight, halfEnd, mul_assoc, ← mul_sum, Sampler.trace_expect]
  rfl

/-- Bridge law for the two walks used to connect prescribed terminals. -/
def paired (t : ℕ) (mixing : ∀ x y, g.pi y / 2 ≤ g.walk t x y) :
    Bridge V (Half V t) where
  pi := g.pi
  positive := g.pi_pos
  total := g.sum_pi
  weight := g.halfWeight t
  nonneg := g.half_nonneg t
  finish := g.halfEnd t
  p := g.walk t
  ending := g.half_expect t
  lower := mixing

theorem half_cost (t : ℕ) (x : V) (f : V → ℝ) :
    ∑ r, g.halfWeight t x r * cost f r =
      ∑ i ∈ range (t+1), (g.walk i).act f x := by
  let s := Sampler.ordinary g.P
  have tail (y : V) :
      ∑ r : Fin t → V, g.halfWeight t x (y,r) * cost f (y,r) =
        g.Q x y * f y + ∑ i ∈ range t, g.Q x y * (g.lazyWalk (i+1)).act f y := by
    change ∑ r : Fin t → V, (g.Q x y * s.trace t y r) * ((y :: List.ofFn r).map f).sum = _
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, mul_assoc]
    rw [← mul_sum, ← sum_mul, s.trace_total, one_mul, ← mul_sum, s.trace_cost, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [lazyWalk, Kernel.steps_succ_last, Kernel.comp_act]
      rfl
  rw [Fintype.sum_prod_type, sum_range_succ']
  simp only [tail, sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [walk, Kernel.comp_act]; rfl
  · rw [walk, lazyWalk, Kernel.steps_zero, Kernel.comp_idle]
    rfl

omit [DecidableEq V] in
private theorem valid_ordinary {p : Kernel V} {x y : V} {r : List V}
    (valid : (Sampler.ordinary p).Valid x r y) :
    (x :: r).IsChain (fun u v => 0 < p u v) ∧ y ∈ x :: r := by
  induction r generalizing x with
  | nil => simp [Sampler.Valid] at valid; subst y; simp
  | cons v r ih =>
    rw [Sampler.Valid] at valid
    have tail := ih (x := v) valid.2
    exact ⟨List.isChain_cons_cons.mpr ⟨valid.1, tail.1⟩, List.mem_cons_of_mem _ tail.2⟩

/-- The endpoint belongs to the recorded list even for zero lazy steps.
Only the lazy part can introduce a hold in a simple graph. -/
theorem half_valid {x : V} {r : Half V t} (pos : 0 < g.halfWeight t x r) :
    (x :: states r).IsChain (fun u v => u = v ∨ 0 < g.w u v) ∧
      g.halfEnd t x r ∈ states r := by
  have qpos := pos_of_mul_pos_left pos ((Sampler.ordinary g.P).trace_nonneg _ _ _)
  have tpos := pos_of_mul_pos_right pos (g.Q.nonneg x r.1)
  have data := valid_ordinary ((Sampler.ordinary g.P).valid_trace tpos)
  have wpos (u v : V) (h : 0 < g.Q u v) : 0 < g.w u v := by
    rw [← g.degree_Q u v]
    exact mul_pos (g.degree_pos u) h
  refine ⟨List.isChain_cons_cons.mpr ⟨Or.inr (wpos _ _ qpos), ?_⟩, data.2⟩
  apply data.1.imp
  intro u v h
  by_cases he : u = v
  · exact Or.inl he
  · refine Or.inr (wpos u v ?_)
    simp only [P, Kernel.hold_apply, Kernel.idle_apply, ite_eq_right he, zero_add] at h
    linarith

end Chain
end
end LargeTransversals.Upper.Mix

end
