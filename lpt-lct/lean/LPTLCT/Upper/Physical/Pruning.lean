module

public import LPTLCT.Upper.ArmEstimates
public import LPTLCT.Upper.Physical.Protect
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

section

/-!
# Choosing and measuring a block off the second member

Only after the protected vertices have been fixed do we choose the second
member. Its maximal disjoint block carries the original marks, and hence has
a controlled circumference. The same exponent controls the clipping allowance.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Search

namespace Physical.Rate

variable {k n c r : ℕ} {ξ v u w : ℝ}

theorem UB.divide_floor (num : UB k n u) (den : LB k c w) (large : Large ξ k) :
    UB k (n/c) (u-w) := by
  rw [UB,Real.rpow_sub large.kpos,le_div_iff₀ (Real.rpow_pos_of_pos large.kpos w)]
  refine (mul_le_mul_of_nonneg_left den.val (Nat.cast_nonneg _)).trans ?_
  exact (show ((n/c:ℕ):ℝ)*c ≤ n by exact_mod_cast Nat.div_mul_le_self n c).trans num.val

theorem Large.block_base (large : Large ξ k) : 1000000 ≤ k := by
  apply (large.constant _ (by decide)).le large.own.2 large
  have h := large.small
  unfold sl η
  linarith

theorem Large.block_order (large : Large ξ k) (order : UB k n (2+a ξ)) : 10^9*n < k^3 := by
  apply ((large.constant (10^9) (by decide)).mul order large).lt (large.own.2.power 3) large
  have h := large.pos
  norm_num
  unfold sl η a
  linarith

/-- The clipped walk allowance is O((n/c) log c), with integer rounding. -/
theorem Large.block_dirt (large : Large ξ k) (order : UB k n (2+a ξ))
    (nr : r ≤ n) (nc : c ≤ n) (low : LB k c (1+v-η ξ)) :
    UB k (dirt r c) (1+a ξ-v+2*η ξ) := by
  have size := large.block_order order
  have log : UB k (logK c) (sl ξ) := large.logs c (by omega)
  have sum : UB k (r+c) (2+a ξ+sl ξ) :=
    (order.shrink nr).add (order.shrink nc) large le_rfl le_rfl
  have top := ((large.constant 10000 (by decide)).mul sum large).mul log large
  apply (top.divide_floor low large).mono large
  have hp := large.ηpos
  unfold sl
  linarith

theorem Large.block_measure (large : Large ξ k) (order : UB k n (2+a ξ))
    (nr : r ≤ n) (nc : c ≤ n) (lo : k ≤ 10^7*c) (hi : k*c ≤ 10^7*n) :
    ∃ v, AtBlock ξ v k c (dirt r c) := by
  have hp := large.ηpos
  have coeff : (10:ℝ)^7 ≤ (k:ℝ)^η ξ :=
    (show (10:ℝ)^7 ≤ 10^40 by norm_num).trans
      (large.constants.trans (Real.rpow_le_rpow_of_exponent_le large.one (by unfold sl; linarith)))
  have nonneg : 0 ≤ a ξ := by
    have := large.small
    unfold a
    linarith
  obtain ⟨vl,vh,low,high⟩ := ArmNumbers.measure large.base nonneg hp.le coeff order.val lo hi
  exact ⟨_,vl,vh,low,high,large.block_dirt order nr nc low⟩

end Physical.Rate

namespace Search.Global

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {D X P Y : Finset V} {k : ℕ} {ξ x : ℝ}
  (gl : Global G F D X ξ x k)

include gl

theorem choose_missed (cheap : h F ∅ D + h F D Y < k) :
    ∃ P ∈ F, Disjoint P D ∧ Disjoint P Y := by
  have split := h_split F ∅ D Y
  rw [empty_union] at split
  obtain ⟨P,hp,d⟩ := exists_missed_of_h_lt ((split.trans_lt cheap).trans_eq gl.tau.symm)
  exact ⟨P,hp,disjoint_union_right.mp d⟩

theorem choose_half (cheap : 2*h F D Y ≤ k) :
    ∃ P ∈ F, Disjoint P D ∧ Disjoint P Y := by
  apply gl.choose_missed
  have := gl.big
  have := gl.cheap
  omega

/-- Pass from the original cycle to a maximal block avoiding the chosen
second member. The exponent is selected after this member is known. -/
theorem measureBlock (large : Physical.Rate.Large ξ k) (hp : P ∈ F) (miss : Disjoint P D) :
    ∃ J v, BlockOff G J P ∧ D ⊆ J ∧ 100*(0+1) ≤ circumference G J ∧
      Physical.Rate.AtBlock ξ v k (circumference G J) (Physical.dirt P.card (circumference G J)) := by
  obtain ⟨y,d,hc,e⟩ := gl.cycle
  have two : TwoOn G D := by rw [← e]; exact TwoOn.of_cycle hc
  obtain ⟨J,sub,off⟩ := two.max_off miss
  have marks : k/5000 ≤ D.card :=
    gl.marked D (fun x _ hx _ p => ⟨x,hx,p.start_mem_support⟩)
  have clow : D.card ≤ circumference G J := by
    rw [← e,cycle_card hc]
    exact le_circumference hc (e.le.trans sub)
  have big := large.block_base
  have bound : k ≤ 6000*(k/5000) := by omega
  have order : Physical.Rate.UB k (Fintype.card V) (2+a ξ) := gl.order
  have size := large.block_order order
  have high : k*circumference G J ≤ 4*Fintype.card V := by
    have cap := off.circumference_bound hp gl.marked gl.intersect
      (by rw [gl.tau]; exact gl.minimum) gl.best
      (ℓ := Fintype.card V) (fun Q _ => (card_le_univ Q).trans (Nat.le_succ _))
      (by rw [gl.tau]; exact bound) (by rw [gl.tau]; exact size) sub (Nat.zero_le _)
    rwa [gl.tau] at cap
  have small := (circumference_le_card G J).trans (card_le_univ _)
  obtain ⟨v,hv⟩ := large.block_measure order (card_le_univ P) small (by omega) (by omega)
  exact ⟨J,v,off,sub,by omega,hv⟩

theorem measureCheap (large : Physical.Rate.Large ξ k) (cheap : 2*h F D Y ≤ k) :
    ∃ P ∈ F, Disjoint P D ∧ Disjoint P Y ∧ ∃ J v, BlockOff G J P ∧ D ⊆ J ∧
      100*(0+1) ≤ circumference G J ∧
      Physical.Rate.AtBlock ξ v k (circumference G J) (Physical.dirt P.card (circumference G J)) := by
  obtain ⟨P,hp,hd,hy⟩ := gl.choose_half cheap
  exact ⟨P,hp,hd,hy,gl.measureBlock large hp hd⟩

end Search.Global
end LargeTransversals.Upper

end

section

/-!
# Rounding the class and donor counts

The two logarithmic dyadic partitions and all the fixed divisors fit
inside a small fraction of the margin η. Lower bounds are first proved
with floors, then transferred to the ceilings used by the receivers.
-/

namespace LargeTransversals.Upper.Physical.Rate.ClassCounts

open SimpleGraph Finset Search

variable {ξ p : ℝ} {k s g m : ℕ}

private theorem loss (large : Large ξ k) : UB k (16*classLoss k) (3*sl ξ) := by
  have h := (large.constant 1024 (by decide)).mul (large.log_le.power 2) large
  rw [show 16 * classLoss k = 1024 * (logK k)^2 by unfold classLoss; ring]
  exact h.mono large (by norm_num; linarith)

private theorem tenth (large : Large ξ k) (supply : LB k s (1 - η ξ / 1000)) :
    LB k (s/10) (1 - 3*sl ξ) := by
  apply supply.remove large (large.constant 10 (by decide)) (by decide)
  · unfold sl
    linarith only [large.ηpos]
  · unfold sl η
    linarith only [large.small]

theorem dense (large : Large ξ k) (supply : LB k s (1 - η ξ / 1000)) :
    12 * classLoss k < s/10 := by
  apply lt_of_le_of_lt (show 12 * classLoss k ≤ 16 * classLoss k by omega)
  apply (loss large).lt (tenth large supply) large
  unfold sl η
  linarith only [large.small]

theorem rounded_rows (large : Large ξ k) (supply : LB k s (1 - η ξ / 1000)) :
    LB k ((s/10 + 16*classLoss k - 1) / (16*classLoss k)) (1 - η ξ) := by
  have h : 0 < 16 * classLoss k := by unfold classLoss logK; positivity
  apply LB.enlarge (m := (s/10)/(16*classLoss k)) _ (Nat.div_le_div_right (by omega))
  apply (tenth large supply).remove large (loss large) h
  · unfold sl
    linarith only [large.ηpos]
  · unfold η
    linarith only [large.small]

theorem degree (large : Large ξ k)
    (high : p + Physical.lambda ξ p ≤ a ξ / 2 + 2*α₀ ξ)
    (lower : LB k g (1-p-Physical.lambda ξ p-4*η ξ)) :
    12 < g ∧ LB k ((g+15)/16) (1-p-Physical.lambda ξ p-5*η ξ) := by
  have h := high
  unfold a α₀ at h
  constructor
  · apply (large.constant 12 (by decide)).lt lower large
    unfold sl η
    linarith only [large.pos, large.small, h]
  · apply LB.enlarge (m := g/16) _ (Nat.div_le_div_right (by omega))
    apply lower.remove large (large.constant 16 (by decide)) (by decide)
    · unfold sl
      linarith only [large.ηpos]
    · unfold η
      linarith only [large.pos, large.small, h]

theorem stock (large : Large ξ k) (terms : LB k m (1-η ξ)) (many : m ≤ 2*g) :
    LB k g (1-2*η ξ) := by
  apply LB.enlarge (m := m/2) _ (by omega)
  apply terms.remove large (large.constant 2 (by decide)) (by decide)
  · unfold sl
    linarith only [large.ηpos]
  · unfold η
    linarith only [large.small]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D : Finset V} {x : ℝ}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

theorem stock_hi (large : Large ξ k) (lev : Level ξ x p k m s R) (d : Donor C) :
    UB k d.W.card 1 := by
  have hs : s ≤ k :=
    (Nat.le_mul_of_pos_left _ (show 0 < logK k by unfold logK; omega)).trans lev.small
  apply large.own.1.shrink
  exact (card_le_card d.eligible).trans ((C.row_le d.i).trans ((Nat.div_le_self _ _).trans hs))

theorem rows (large : Large ξ k) (lev : Level ξ x p k m s R) (hp : 0 ≤ p) :
    UB k m (1+p+η ξ) := by
  rcases lt_or_ge p (a ξ/2) with low | high
  · rw [lev.rowsSmall low]
    exact (down_hi k (1 - 2*η ξ)).mono large (by linarith only [hp, large.ηpos])
  · exact (lev.rowsLarge high).2

theorem gates (large : Large ξ k) (lev : Level ξ x p k m s R) (hx : 0 ≤ x) (C : Class A) :
    UB k C.gates.card (1+a ξ+η ξ) := by
  have hu : UB k R.pool.card (1+a ξ-x+η ξ/1000) := lev.terminals
  exact (hu.shrink (card_le_card C.sub)).mono large (by linarith only [large.ηpos, hx])

end LargeTransversals.Upper.Physical.Rate.ClassCounts

end

section

/-!
# From a concentrated class to the discrete endgame parameters

The class already records the actual lower bound on line lengths. Its
base-k logarithm may exceed the nominal exponent only by the permitted
rounding margin. Clipping it at the nominal exponent gives the common
parameter for both applications of the collector.
-/

namespace LargeTransversals.Upper.Physical.Rate

open Real Search SimpleGraph Finset

variable {ξ p x : ℝ} {k m s : ℕ}

private theorem measure_line (large : Large ξ k) (phase : Phase ξ p)
    {low : ℕ} (pos : 0 < low) (cap : low ≤ maxLine ξ p k) :
    ∃ F : ℝ, Lines ξ p F ∧ LB k low F ∧ UB k low (F + 10*η ξ + sl ξ) := by
  let y := logb (k : ℝ) (low : ℝ)
  have hy : 0 ≤ y := logb_nonneg large.base (by exact_mod_cast pos)
  have eq : (k : ℝ)^y = low := rpow_logb large.kpos large.base.ne' (by exact_mod_cast pos)
  have upper : UB k low (f ξ p + 10*η ξ + sl ξ) :=
    (large.up_hi (show 0 ≤ f ξ p + 10*η ξ by linarith only [phase.size.1, large.ηpos])).shrink cap
  refine ⟨min (f ξ p) y, ⟨phase, le_min phase.size.1 hy, min_le_left _ _⟩, ?_, ?_⟩
  · exact (rpow_le_rpow_of_exponent_le large.one (min_le_right _ y)).trans_eq eq
  · rcases le_total (f ξ p) y with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact (show UB k low y from eq.ge).mono large (by linarith only [large.ηpos, large.slpos])

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X : Finset V}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

/-- One donor and one length exponent suffice for the whole class. The
parameters are the actual cardinalities and rounded receiver degrees. -/
theorem measureClass (large : Large ξ k) (gl : Global G Fm D X ξ x k)
    (lev : Level ξ x p k m s R) (con : Concentrated ξ p k C) :
    ∃ d : Donor C, ∃ F : ℝ, Data ξ p F k d.W.card
      (Table.rows (d.receivers con.pruned).E).card C.gates.card
      ((s/10 + 16*classLoss k - 1)/(16*classLoss k)) ((C.degree+15)/16) C.low := by
  have phase : Phase ξ p :=
    ⟨large.pos, large.small, lev.phase, lev.hi.trans (sub_le_self _ gl.xlo)⟩
  obtain ⟨hg, hΔ⟩ := ClassCounts.degree (p := p) large phase.hi con.degree
  obtain ⟨d⟩ := C.donor_of_pruned con.clear con.pruned
    ((by decide : 32 ≤ 10^6).trans large.lower) (ClassCounts.dense large lev.supply) hg
  have cap : C.low ≤ maxLine ξ p k :=
    (C.band d.i d.z d.hi).1.trans (C.short d.i d.z d.hi)
  obtain ⟨F, lines, line, line_hi⟩ := measure_line large phase C.low_pos cap
  have card : (Table.rows (d.receivers con.pruned).E).card ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin m)
  exact ⟨d, F, {
    large := large
    lines := lines
    stock := ClassCounts.stock large (con.rows d.i d.row_mem) d.many
    stock_hi := ClassCounts.stock_hi large lev d
    rows := (ClassCounts.rows large lev phase.pp).shrink card
    gates := ClassCounts.gates large lev gl.xlo C
    degree := hΔ
    row_degree := ClassCounts.rounded_rows large lev.supply
    line := line
    line_hi := line_hi
  }⟩

end LargeTransversals.Upper.Physical.Rate

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Uniform margins for rounding, pricing, and the two binary partitions -/

open Filter Search Real

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {m s k : ℕ}
    {ξ x p : ℝ} {R : Search.Field G F D m s (Search.logK k)}

def margin (ξ : ℝ) : ℝ := Search.η ξ / 1000

structure PruneReady (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  large : 1 < (k : ℝ)
  fixed : 20 ≤ (k : ℝ) ^ margin ξ
  cost : 16 * (classLoss k : ℝ) ≤ (k:ℝ)^margin ξ

theorem eventually_pruneReady (hξ : 0 < ξ) (hsmall : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, PruneReady ξ k := by
  let δ := margin ξ / 3
  have hd : 0 < δ := by unfold δ margin η; positivity
  filter_upwards [eventually_gt_atTop (1 : ℕ), Search.Parents.eventually_power hd 1024,
    Search.Parents.eventually_log hd] with k hk fixed logs
  have high : (1:ℝ) < k := by exact_mod_cast hk
  have hp := zero_lt_one.trans high
  have L : (logK k : ℝ) ≤ (k:ℝ)^δ := logs k (Nat.le_self_pow (by decide) _)
  refine ⟨hξ,hsmall,high,?_,?_⟩
  · exact (show (20:ℝ) ≤ 1024 by norm_num).trans (fixed.trans
      (rpow_le_rpow_of_exponent_le high.le (by unfold δ at *; linarith only [hd])))
  calc
    _ = 1024 * ((logK k:ℝ) * (logK k:ℝ)) := by unfold classLoss; push_cast; ring
    _ ≤ (k:ℝ)^δ * ((k:ℝ)^δ * (k:ℝ)^δ) :=
      mul_le_mul fixed (mul_le_mul L L (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (k:ℝ)^margin ξ := by
      rw [← rpow_add hp,← rpow_add hp,show δ+(δ+δ) = margin ξ by unfold δ; ring]

namespace PruneReady

variable (r : PruneReady ξ k)
include r

lemma zero : (0:ℝ) < k := zero_lt_one.trans r.large

lemma eta_pos : 0 < η ξ := by have := r.pos; unfold η; positivity

lemma margin_pos : 0 < margin ξ := by have := r.eta_pos; unfold margin; positivity

lemma phase_nonneg (lev : Level ξ x p k m s R) : 0 ≤ p := by
  rcases lev.phase with eq|hl
  · rw [eq]
  unfold κ a α₀ at hl
  linarith only [hl,r.small,r.pos]

lemma count_large (lev : Level ξ x p k m s R) : 20 ≤ s := by
  have comp : margin ξ ≤ 1 - η ξ / 1000 := by unfold margin η; linarith only [r.small]
  have : (20:ℝ) ≤ s := r.fixed.trans
    ((rpow_le_rpow_of_exponent_le r.large.le comp).trans lev.supply)
  exact_mod_cast this

lemma tenth_large (lev : Level ξ x p k m s R) :
    (k:ℝ)^(1-2*margin ξ) ≤ ((s/10:ℕ):ℝ) := by
  have hs := r.count_large lev
  have cast : (s:ℝ) ≤ 20*((s/10:ℕ):ℝ) := by exact_mod_cast (by omega : s ≤ 20*(s/10))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 20)
  calc
    _ ≤ (k:ℝ)^margin ξ * (k:ℝ)^(1-2*margin ξ) :=
      mul_le_mul_of_nonneg_right r.fixed (rpow_pos_of_pos r.zero _).le
    _ = (k:ℝ)^(1-η ξ/1000) := by
      rw [← rpow_add r.zero]; congr 1; unfold margin; ring
    _ ≤ (s:ℝ) := lev.supply
    _ ≤ _ := cast

lemma rows_low (lev : Level ξ x p k m s R) (low : p < a ξ/2) :
    (k:ℝ)^(1-2*η ξ-margin ξ) ≤ (m:ℝ) := by
  rw [lev.rowsSmall low,Q]
  apply Search.Parents.rpow_le_floor r.large.le
    ((show (2:ℝ) ≤ 20 by norm_num).trans r.fixed)
  · unfold margin η; linarith only [r.small]
  · linarith

lemma rows_high (lev : Level ξ x p k m s R) (high : a ξ/2 ≤ p) :
    (k:ℝ)^(1+p-2*η ξ-margin ξ) ≤ (m:ℝ) :=
  (rpow_le_rpow_of_exponent_le r.large.le (sub_le_self _ r.margin_pos.le)).trans
    (lev.rowsLarge high).1

lemma row_positive (lev : Level ξ x p k m s R) : 0 < m := by
  have hm : (0:ℝ) < m := by
    rcases lt_or_ge p (a ξ/2) with h|h
    · exact (rpow_pos_of_pos r.zero _).trans_le (r.rows_low lev h)
    · exact (rpow_pos_of_pos r.zero _).trans_le (r.rows_high lev h)
  exact_mod_cast hm

lemma row_upper (gl : Global G F D X ξ x k) (lev : Level ξ x p k m s R) :
    m ≤ k^4 := by
  have hm : (m:ℝ) ≤ (k:ℝ)^(4:ℝ) := by
    rcases lt_or_ge p (a ξ/2) with h|h
    · rw [lev.rowsSmall h,Q]
      exact (Nat.floor_le (rpow_pos_of_pos r.zero _).le).trans
        (rpow_le_rpow_of_exponent_le r.large.le (by linarith only [r.eta_pos]))
    · refine (lev.rowsLarge h).2.trans (rpow_le_rpow_of_exponent_le r.large.le ?_)
      have := lev.hi
      unfold a at this
      unfold η
      linarith only [this,gl.xlo,r.pos,r.small]
  norm_num at hm
  exact_mod_cast hm

lemma time_upper (lev : Level ξ x p k m s R) :
    maxLine ξ p k ≤ k^4 := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le r.large.le
  have := r.phase_nonneg lev
  unfold a η
  norm_num
  linarith only [this,r.pos,r.small]

end PruneReady

lemma binary_limit {w k : ℕ} (bound : w ≤ k^4) : w < 2^(4*logK k) := by
  have hw := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  rw [mul_comm,pow_mul]
  exact bound.trans_lt (Nat.pow_lt_pow_left hw (by decide))

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Pruning a length class without changing its stored paths -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace Class

variable {A : LineFamily R b T} {C U : Class A} {q loss : ℕ}

theorem restrict_length {i : Fin m} {y : V}
    (sup : (i,y) ∈ C.entries) (sub : (i,y) ∈ U.entries) :
    (C.path i y sup).verts = (U.path i y sub).verts := by
  have eq : C.index i y sup = U.index i y sub :=
    A.terminal_inj i ((C.endpoint i y sup).trans (U.endpoint i y sub).symm)
  unfold path
  rw [eq]

lemma ClearStarts.subset (hc : C.ClearStarts) (sub : U.entries ⊆ C.entries) :
    U.ClearStarts := fun i hi =>
  Disjoint.mono_left (Table.gates_mono sub) (hc i (Table.rows_mono sub hi))

/-- Charge b per old row and loss·degree per old gate. Each charge
accounts for at most one quarter of the original scaled mass. -/
theorem prune (dy : C.Dyadic) (few : C.rows.card ≤ q) (pos : 0 < loss)
    (mass : q*b ≤ loss*C.entries.card) :
    ∃ U : Class A, U.entries ⊆ C.entries ∧ U.low = C.low ∧ U.degree = C.degree ∧
      U.Pruned q loss := by
  have rowsCost : b*C.rows.card ≤ loss*C.entries.card :=
    (Nat.mul_le_mul_left _ few).trans ((mul_comm b q).trans_le mass)
  have colsCost : loss*C.degree*C.gates.card ≤ loss*C.entries.card := by
    rw [mul_assoc,mul_comm C.degree]
    exact Nat.mul_le_mul_left _ dy.lower
  have live : 0 < loss*C.entries.card := Nat.mul_pos pos (card_pos.mpr C.nonempty)
  have budget : b*C.rows.card + loss*C.degree*C.gates.card < 4*loss*C.entries.card := by
    rw [mul_assoc 4]; omega
  obtain ⟨H,sub,nonempty,left,row,col⟩ :=
    Table.prune_scaled C.entries b (loss*C.degree) (4*loss) (by positivity) budget
  let U : Class A := {
    entries := H
    nonempty := nonempty
    low := C.low
    degree := C.degree
    pow_low := C.pow_low
    pow_degree := C.pow_degree
    serves := fun i y h => C.serves _ _ (sub h) }
  refine ⟨U,sub,rfl,rfl,?_,?_,row⟩
  · change q*b ≤ 2*loss*H.card
    change 4*loss*C.entries.card ≤ 4*loss*H.card + (b*C.rows.card + loss*C.degree*C.gates.card)
      at left
    rw [mul_assoc 4 loss,mul_assoc 4 loss] at left
    rw [mul_assoc 2 loss]
    omega
  · intro y hy
    constructor
    · apply Nat.le_of_mul_le_mul_left _ pos
      exact (col y hy).trans_eq (by change 4*loss*(Table.parents H y).card =
        loss*(4*(Table.parents H y).card); ring)
    · exact (card_le_card (Table.parents_mono sub y)).trans_lt
        (dy y (Table.gates_mono sub hy)).2

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## From priced lines to a pruned dyadic class -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace LineFamily
variable (A : LineFamily R b T) {M N : ℕ}

theorem pruned (S : Finset (Fin m)) (ne : S.Nonempty) (pos : 0 < b)
    (size : S.card < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.rows ⊆ S ∧ C.Pruned S.card (M*N) := by
  obtain ⟨C,sub,dy,bound⟩ := A.dyadic S ne pos size time
  have loss : 0 < M*N := by
    have := Nat.mul_pos (card_pos.mpr ne) pos
    exact Nat.pos_of_mul_pos_right (this.trans_le bound)
  obtain ⟨U,part,_,_,pr⟩ := Class.prune dy (card_le_card sub) loss bound
  exact ⟨U,(Table.rows_mono part).trans sub,pr⟩

theorem pruned_clear (S : Finset (Fin m)) (ne : S.Nonempty) (pos : 0 < b)
    (size : S.card < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.rows ⊆ S ∧ C.ClearStarts ∧ C.Pruned S.card (4*M*N) := by
  obtain ⟨C,sub,clear,dy,bound⟩ := A.dyadic_clear S ne pos size time
  have loss : 0 < 4*M*N := by
    have := Nat.mul_pos (card_pos.mpr ne) pos
    exact Nat.pos_of_mul_pos_right (this.trans_le bound)
  obtain ⟨U,part,_,_,pr⟩ := Class.prune dy (card_le_card sub) loss bound
  exact ⟨U,(Table.rows_mono part).trans sub,clear.subset part,pr⟩

theorem pruned_all (pos : 0 < m) (count : 0 < b) (size : m < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.ClearStarts ∧ C.Pruned m (4*M*N) := by
  have n : (univ : Finset (Fin m)).card = m := by simp
  obtain ⟨C,_,clear,pr⟩ := A.pruned_clear univ (card_pos.mp (n.trans_gt pos)) count
    (n.trans_lt size) time
  rw [n] at pr
  exact ⟨C,clear,pr⟩

end LineFamily

namespace Class

variable {A : LineFamily R b T} {C : Class A} {q loss : ℕ}

theorem Pruned.product (pr : C.Pruned q loss) :
    q*b ≤ 4*loss*C.gates.card*C.degree :=
  pr.mass.trans ((Nat.mul_le_mul_left _ pr.upper).trans_eq (by ring))

theorem Pruned.parents_product (pr : C.Pruned q loss) (y : V) (hy : y ∈ C.gates) :
    q*b ≤ 16*loss*C.gates.card*(C.parents y).card := by
  exact pr.product.trans ((Nat.mul_le_mul_left _ (pr.columns y hy).1).trans_eq (by ring))

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Pricing and degree estimates uniform in the current search level -/

open Filter Search Real

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {m s k : ℕ}
    {ξ x p : ℝ} {R : Search.Field G F D m s (Search.logK k)}

lemma classLoss_pos (k : ℕ) : 0 < classLoss k := by unfold classLoss logK; positivity

namespace PruneReady
variable (r : PruneReady ξ k)
include r

/-- Compare against all s/2 available paths in the row, counting the
actual terminal endpoints instead of the whole common pool. -/
theorem price_volume (gl : Global G F D X ξ x k) (lev : Level ξ x p k m s R)
    (i : Fin m) :
    (R.row i).C.card + s/2 ≤ (s/2 - s/10) * maxLine ξ p k := by
  have count := r.count_large lev
  have hs : s ≤ k := (Nat.le_mul_of_pos_left _
    (show 0 < logK k by unfold logK; omega)).trans lev.small
  have half : ((s/2:ℕ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : s/2 ≤ k)
  have high : (k:ℝ) ≤ (k:ℝ)^(1+a ξ-p+4*η ξ) := by
    have e : (1:ℝ) ≤ 1+a ξ-p+4*η ξ := by linarith only [lev.hi,gl.xlo,r.eta_pos]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le r.large.le e
  have scale : (s:ℝ) ≤ 4*((s/2 - s/10 : ℕ):ℝ) := by
    exact_mod_cast (by omega : s ≤ 4*(s/2 - s/10))
  have price : 8 * (k:ℝ)^(1+a ξ-p+4*η ξ) ≤ (s:ℝ) * (maxLine ξ p k : ℝ) := by
    calc
      _ ≤ (k:ℝ)^margin ξ * (k:ℝ)^(1+a ξ-p+4*η ξ) :=
        mul_le_mul_of_nonneg_right ((show (8:ℝ) ≤ 20 by norm_num).trans r.fixed)
          (rpow_pos_of_pos r.zero _).le
      _ ≤ (k:ℝ)^(1-η ξ/1000) * (k:ℝ)^(a ξ-p+10*η ξ) := by
        rw [← rpow_add r.zero, ← rpow_add r.zero]
        apply rpow_le_rpow_of_exponent_le r.large.le
        unfold margin
        linarith only [r.eta_pos]
      _ ≤ _ := mul_le_mul lev.supply (Nat.le_ceil _) (rpow_pos_of_pos r.zero _).le (by positivity)
  have result : (((R.row i).C.card : ℝ) + ((s/2:ℕ):ℝ)) ≤
      ((s/2 - s/10 : ℕ):ℝ) * (maxLine ξ p k : ℝ) := by
    have bound := mul_le_mul_of_nonneg_right scale
      (Nat.cast_nonneg (α:=ℝ) (maxLine ξ p k))
    linarith only [price,bound,half,high,lev.volume i]
  exact_mod_cast result

theorem select (gl : Global G F D X ξ x k) (lev : Level ξ x p k m s R) :
    ∃ A : LineFamily R (s/10) (maxLine ξ p k), ∃ C : Class A,
      C.ClearStarts ∧ C.Pruned m (classLoss k) := by
  have count := r.count_large lev
  obtain ⟨A⟩ := tenth_lines R (by omega) (r.price_volume gl lev)
  obtain ⟨C,clear,pr⟩ := A.pruned_all (r.row_positive lev) (by omega)
    (binary_limit (r.row_upper gl lev)) (binary_limit (r.time_upper lev))
  rw [show 4*(4*logK k)*(4*logK k) = classLoss k by unfold classLoss; ring] at pr
  exact ⟨A,C,clear,pr⟩

theorem product {ρ : ℝ} (lev : Level ξ x p k m s R)
    (rows : (k:ℝ)^(1+ρ-2*η ξ-margin ξ) ≤ (m:ℝ)) {H d : ℕ}
    (bill : m*(s/10) ≤ 16*classLoss k*H*d) :
    (k:ℝ)^(2+ρ-2*η ξ-4*margin ξ) ≤ (H:ℝ)*d := by
  have cast : (m:ℝ) * ((s/10:ℕ):ℝ) ≤ 16*(classLoss k:ℝ)*H*d := by exact_mod_cast bill
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos r.zero (margin ξ))
  calc
    _ = (k:ℝ)^(1+ρ-2*η ξ-margin ξ) * (k:ℝ)^(1-2*margin ξ) := by
      rw [← rpow_add r.zero, ← rpow_add r.zero]
      congr 1
      ring
    _ ≤ (m:ℝ) * ((s/10:ℕ):ℝ) :=
      mul_le_mul rows (r.tenth_large lev) (rpow_pos_of_pos r.zero _).le (by positivity)
    _ ≤ _ := cast.trans (by
      rw [mul_assoc (16*(classLoss k:ℝ))]
      exact mul_le_mul_of_nonneg_right r.cost (by positivity))

variable {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

theorem dense_rows (lev : Level ξ x p k m s R) (pr : C.Pruned m (classLoss k)) :
    ∀ i ∈ C.rows, (k:ℝ)^(1-η ξ) ≤ ((C.terms i).card:ℝ) := by
  intro i hi
  have pos : 0 < (classLoss k : ℝ) := by exact_mod_cast classLoss_pos k
  have bound : (4:ℝ)*(classLoss k:ℝ) ≤ (k:ℝ)^margin ξ :=
    le_trans (by linarith only [pos] : 4*(classLoss k:ℝ) ≤ 16*classLoss k) r.cost
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4*(classLoss k:ℝ))
  calc
    _ ≤ (k:ℝ)^margin ξ * (k:ℝ)^(1-η ξ) :=
      mul_le_mul_of_nonneg_right bound (rpow_pos_of_pos r.zero _).le
    _ ≤ (k:ℝ)^(1-2*margin ξ) := by
      rw [← rpow_add r.zero]
      apply rpow_le_rpow_of_exponent_le r.large.le
      unfold margin
      linarith only [r.eta_pos]
    _ ≤ ((s/10:ℕ):ℝ) := r.tenth_large lev
    _ ≤ _ := by exact_mod_cast pr.dense i hi

theorem degree_product {ρ : ℝ} (lev : Level ξ x p k m s R)
    (pr : C.Pruned m (classLoss k))
    (rows : (k:ℝ)^(1+ρ-2*η ξ-margin ξ) ≤ (m:ℝ)) :
    (k:ℝ)^(2+ρ-2*η ξ-4*margin ξ) ≤ (C.gates.card:ℝ)*C.degree := by
  apply r.product lev rows
  exact pr.product.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16))))

end PruneReady

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Numerical size of the retained set of terminal vertices -/

open Filter Search Real

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {m s k : ℕ}
    {ξ x p : ℝ} {R : Search.Field G F D m s (Search.logK k)}

/-- Cap the logarithmic gate count at the admissible exponent.
The pool bound controls the discrepancy introduced by the cap. -/
def gateExponent (ξ x : ℝ) (k H : ℕ) : ℝ :=
  min (Real.logb (k:ℝ) (H:ℝ) - 1) (a ξ - x)

theorem gate_bound (lev : Level ξ x p k m s R) {A : LineFamily R (s/10) (maxLine ξ p k)}
    (C : Class A) : (C.gates.card:ℝ) ≤ (k:ℝ)^(1+a ξ-x+margin ξ) :=
  (Nat.cast_le.mpr (card_le_card C.sub)).trans lev.terminals

namespace PruneReady

variable (r : PruneReady ξ k)
include r

lemma gate_interval {H : ℕ} (pos : 0 < H) (upper : (H:ℝ) ≤ (k:ℝ)^(1+a ξ-x+margin ξ)) :
    let β := gateExponent ξ x k H
    (k:ℝ)^(1+β-η ξ/16) ≤ H ∧ (H:ℝ) ≤ (k:ℝ)^(1+β+η ξ/16) := by
  have hp : (0:ℝ) < H := by exact_mod_cast pos
  have eq := Real.rpow_logb r.zero r.large.ne' hp
  have above : Real.logb (k:ℝ) (H:ℝ) ≤ 1+a ξ-x+margin ξ :=
    (strictMono_rpow_of_base_gt_one r.large).le_iff_le.mp (eq.trans_le upper)
  let e := Real.logb (k:ℝ) (H:ℝ)
  let β := gateExponent ξ x k H
  have low : 1+β-η ξ/16 ≤ e := by
    have h : β ≤ e-1 := min_le_left _ _
    linarith only [h,r.eta_pos]
  have high : e ≤ 1+β+η ξ/16 := by
    have h : e-1-η ξ/16 ≤ β := by
      apply le_min
      · linarith only [r.eta_pos]
      · unfold e
        unfold margin at above
        linarith only [above,r.eta_pos]
    linarith only [h]
  exact ⟨(rpow_le_rpow_of_exponent_le r.large.le low).trans_eq eq,
    eq.symm.trans_le (rpow_le_rpow_of_exponent_le r.large.le high)⟩

variable {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

lemma high_degree (gl : Global G F D X ξ x k) (lev : Level ξ x p k m s R)
    (pr : C.Pruned m (classLoss k)) (high : a ξ/2 ≤ p) :
    (k:ℝ)^(1-p-lambda ξ p-4*η ξ) ≤ C.degree := by
  have h := r.degree_product lev pr (r.rows_high lev high)
  rw [lambda,ite_eq_right (not_lt_of_ge high)]
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos r.zero (1+a ξ-x+margin ξ))
  rw [← rpow_add r.zero]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (gate_bound lev C)
    (Nat.cast_nonneg _)))
  apply rpow_le_rpow_of_exponent_le r.large.le
  unfold margin
  linarith only [gl.xlo,r.eta_pos]

lemma low_product (lev : Level ξ x p k m s R)
    (pr : C.Pruned m (classLoss k)) (low : p < a ξ/2) :
    (k:ℝ)^(2-2*η ξ-4*margin ξ) ≤ (C.gates.card:ℝ)*C.degree := by
  have h := r.degree_product (ρ:=0) lev pr (by rw [add_zero]; exact r.rows_low lev low)
  rwa [add_zero] at h

lemma exponent_progress (lev : Level ξ x p k m s R) (pr : C.Pruned m (classLoss k))
    (low : p < a ξ/2) (spread : (C.degree:ℝ) < (k:ℝ)^(1-p-lambda ξ p-4*η ξ))
    {β : ℝ} (upper : (C.gates.card:ℝ) ≤ (k:ℝ)^(1+β+η ξ/16)) :
    p + jump ξ p - 6*η ξ ≤ β := by
  rw [lambda,ite_eq_left low] at spread
  have pos : (0:ℝ) < C.gates.card := by exact_mod_cast card_pos.mpr C.gates_nonempty
  have cross := (r.low_product lev pr low).trans_lt
    ((mul_lt_mul_of_pos_left spread pos).trans_le
      (mul_le_mul_of_nonneg_right upper (rpow_pos_of_pos r.zero _).le))
  rw [← rpow_add r.zero] at cross
  have h := (strictMono_rpow_of_base_gt_one r.large).lt_iff_lt.mp cross
  unfold margin at h
  linarith only [h,r.eta_pos]

lemma available_parents (lev : Level ξ x p k m s R) (pr : C.Pruned m (classLoss k))
    (low : p < a ξ/2) {β : ℝ}
    (upper : (C.gates.card:ℝ) ≤ (k:ℝ)^(1+β+η ξ/16)) :
    ∀ y ∈ C.gates, Delta ξ β k ≤ (C.parents y).card := by
  intro y hy
  have mass := r.product (ρ:=0) lev (by rw [add_zero]; exact r.rows_low lev low)
    (pr.parents_product y hy)
  have h : (k:ℝ)^(1-2*η ξ-β-η ξ/8) ≤ ((C.parents y).card:ℝ) := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos r.zero (1+β+η ξ/16))
    rw [← rpow_add r.zero]
    refine le_trans ?_ (mass.trans (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)))
    apply rpow_le_rpow_of_exponent_le r.large.le
    unfold margin
    linarith only [r.eta_pos]
  exact Nat.cast_le.mp ((Nat.floor_le (rpow_pos_of_pos r.zero _).le).trans h)

end PruneReady

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-!
# Concentrated or dispersed exits

For all sufficiently large k the supplied physical field either gives
the next search bucket outright, or has a common length class with
enough lines at every retained row and gate. The constants are uniform
in all data except the fixed exponent slack.
-/

open Filter Search Real

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {m s k : ℕ}
    {ξ x p : ℝ} {R : Search.Field G F D m s (Search.logK k)}

namespace PruneReady

variable (r : PruneReady ξ k)
include r

theorem advance (lev : Level ξ x p k m s R)
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}
    (pr : C.Pruned m (classLoss k)) (low : p < a ξ / 2)
    (spread : (C.degree:ℝ) < (k:ℝ)^(1-p-lambda ξ p-4*η ξ)) :
    Search.Advance ξ x p k R := by
  let β := gateExponent ξ x k C.gates.card
  obtain ⟨lower,upper⟩ := r.gate_interval (card_pos.mpr C.gates_nonempty) (gate_bound lev C)
  have progress := r.exponent_progress lev pr low spread upper
  have available := r.available_parents lev pr low upper
  exact ⟨low,β,progress,min_le_right _ _,C.bucket (Delta ξ β k) available,lower,upper⟩

theorem alternatives (gl : Global G F D X ξ x k) (lev : Level ξ x p k m s R) :
    Search.Advance ξ x p k R ∨
      ∃ A : LineFamily R (s/10) (maxLine ξ p k), ∃ C : Class A, Concentrated ξ p k C := by
  obtain ⟨A,C,clear,pr⟩ := r.select gl lev
  by_cases dense : (k:ℝ)^(1-p-lambda ξ p-4*η ξ) ≤ (C.degree:ℝ)
  · exact .inr ⟨A,C,clear,pr,dense,r.dense_rows lev pr⟩
  have low : p < a ξ/2 := lt_of_not_ge fun high => dense (r.high_degree gl lev pr high)
  exact .inl (r.advance lev pr low (lt_of_not_ge dense))

end PruneReady

theorem concentration : Concentration := by
  intro ξ pos small
  filter_upwards [eventually_pruneReady pos small] with k ready
  intro V dec fin G F D X x gl p m s R lev
  exact ready.alternatives gl lev

end LargeTransversals.Upper.Physical

end

end
