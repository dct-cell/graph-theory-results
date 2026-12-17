module

public import LPTLCT.Upper.Physical.Pruning
public import LPTLCT.Upper.Closing.Triples
public import LPTLCT.Upper.Closing.Repeated
public import LPTLCT.Upper.Rail.ThreeContacts

@[expose] public section

section

noncomputable section

/-!
# Common scales for the two closing arguments at order below the cube

All powers have base the transversal number k. The exponent v of the
missed block is measured after the rows and their donor have been fixed.
Only the bounds on the table and the clipping allowance enter the two
arithmetic comparisons.
-/

namespace LargeTransversals.Upper.Physical.CubeGain

open Finset Filter Real Search Rate SimpleGraph

abbrev loss (ξ : ℝ) : ℝ := ξ / 100
def wide (ξ v : ℝ) (k : ℕ) := Rate.up k (v + 10 * loss ξ)
def high (ξ v : ℝ) (k : ℕ) := Rate.up k (v + 20 * loss ξ)
def triples (ξ : ℝ) (k : ℕ) := Rate.down k (1 - 2 * loss ξ)

/-- Bounds on the surviving donor terminals, full receiving table and
column degrees. N can count columns from before the donor selection. -/
structure TableSize (ξ : ℝ) (k K M N r₀ Δ : ℕ) : Prop where
  stock : LB k K (1 - loss ξ)
  stock_hi : K ≤ k
  rows : UB k M (1 + (1 - ξ) + η ξ)
  columns : UB k N (1 + (1 - ξ) + η ξ)
  row_degree : LB k r₀ (1 - loss ξ)
  degree : LB k Δ (1 - 7 * loss ξ)

/-- The same measured block is used for the large and small list cases. -/
structure At (ξ v : ℝ) (k c B : ℕ) : Prop where
  lo : 0 ≤ v
  hi : v ≤ 1 - ξ
  long : LB k c (1 + v - η ξ)
  short : UB k c (1 + v + η ξ)
  dirt : UB k B (1 + (1 - ξ) - v + 2 * η ξ)

/-- All assumptions about the size of k are chosen before the graph,
the block and the receiving table. -/
structure Ready (ξ c₀ : ℝ) (k : ℕ) : Prop where
  large : Large ξ k
  coefficient : (k:ℝ)^(-η ξ) ≤ c₀

variable {ξ c₀ v : ℝ} {k n c r B K M N r₀ Δ : ℕ}

theorem eventually_ready (pos : 0 < ξ) (small : ξ ≤ 1/1000) (co : 0 < c₀) :
    ∀ᶠ k : ℕ in atTop, Ready ξ c₀ k := by
  have hp : 0 < η ξ := by unfold η; positivity
  filter_upwards [eventually_large pos small, Search.Parents.eventually_power hp (c₀⁻¹)]
    with k large coeff
  refine ⟨large,?_⟩
  rw [rpow_neg large.kpos.le]
  exact (inv_le_comm₀ (rpow_pos_of_pos large.kpos _) co).mpr coeff

namespace Ready

variable (q : Ready ξ c₀ k)
include q

theorem order_cube (order : UB k n (2 + (1 - ξ))) : n ≤ k^3 := by
  apply order.le (q.large.own.2.power 3) q.large
  norm_num
  linarith only [q.large.pos]

theorem order_strict (order : UB k n (2 + (1 - ξ))) : 10^9*n < k^3 := by
  apply ((q.large.constant (10^9) (by decide)).mul order q.large).lt
    (q.large.own.2.power 3) q.large
  norm_num
  unfold sl η
  linarith only [q.large.pos]

/-- The price of all discarded connecting paths for one missed member. -/
theorem clipped (order : UB k n (2 + (1 - ξ))) (nr : r ≤ n) (nc : c ≤ n)
    (lower : LB k c (1 + v - η ξ)) :
    UB k (dirt r c) (1 + (1 - ξ) - v + 2 * η ξ) := by
  have g := q.large
  have log : UB k (logK c) (sl ξ) := g.logs c (nc.trans (q.order_cube order))
  have sum : UB k (r+c) (2 + (1 - ξ) + sl ξ) :=
    (order.shrink nr).add (order.shrink nc) g le_rfl le_rfl
  have top := ((g.constant 10000 (by decide)).mul sum g).mul log g
  apply (top.divide_floor lower g).mono g
  unfold sl
  linarith only [g.ηpos]

theorem measure (order : UB k n (2 + (1 - ξ))) (nr : r ≤ n) (nc : c ≤ n)
    (lo : k ≤ 10^7*c) (hi : k*c ≤ 10^7*n) :
    ∃ v, At ξ v k c (dirt r c) := by
  have g := q.large
  have coeff : (10:ℝ)^7 ≤ (k:ℝ)^η ξ :=
    (show (10:ℝ)^7 ≤ 10^40 by norm_num).trans
      (g.constants.trans (rpow_le_rpow_of_exponent_le g.one (by unfold sl; linarith only [g.ηpos])))
  have top : 0 ≤ 1 - ξ := by linarith only [g.small]
  obtain ⟨lo',hi',low,upper⟩ := ArmNumbers.measure g.base top g.ηpos.le coeff order.val lo hi
  exact ⟨_,lo',hi',low,upper,q.clipped order nr nc low⟩

theorem width (a : At ξ v k c B) : 10000 ≤ wide ξ v k := by
  apply (q.large.constant 10000 (by decide)).le (up_lo _ _) q.large
  unfold sl η loss
  linarith only [q.large.pos,a.lo]

theorem width_hi (a : At ξ v k c B) : UB k (wide ξ v k) (v + 10 * loss ξ + sl ξ) :=
  q.large.up_hi (by unfold loss; linarith only [q.large.pos,a.lo])

theorem degree (d : TableSize ξ k K M N r₀ Δ) (a : At ξ v k c B) :
    wide ξ v k ≤ Δ := by
  apply (q.width_hi a).le d.degree q.large
  unfold sl η loss
  linarith only [q.large.pos,a.hi]

theorem dirty (d : TableSize ξ k K M N r₀ Δ) (a : At ξ v k c B) :
    100 * B * wide ξ v k ≤ K * Δ := by
  have g := q.large
  apply (((g.constant 100 (by decide)).mul a.dirt g).mul (q.width_hi a) g).le
    (d.stock.mul d.degree g) g
  unfold sl η loss
  linarith only [g.pos]

/-- Common comparison for chains whose count does not exceed k. -/
theorem gain {h span : ℕ} {u w : ℝ} (a : At ξ v k c B)
    (count : LB k h u) (many : h ≤ k) (length : LB k span w)
    (space : loss ξ + (1 + v + η ξ) < -η ξ + w + u) :
    (h:ℝ)^(loss ξ) * c < c₀ * (span:ℝ) * h := by
  have g := q.large
  have pos : 0 < loss ξ := by unfold loss; have := g.pos; positivity
  have left := mul_le_mul
    (rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr many : (h:ℝ) ≤ k) pos.le)
    a.short.val (Nat.cast_nonneg _) (rpow_pos_of_pos g.kpos _).le
  have first := mul_le_mul q.coefficient length.val (rpow_pos_of_pos g.kpos _).le
    ((rpow_pos_of_pos g.kpos _).le.trans q.coefficient)
  have right := mul_le_mul first count.val (rpow_pos_of_pos g.kpos _).le
    (mul_nonneg ((rpow_pos_of_pos g.kpos _).le.trans q.coefficient) (Nat.cast_nonneg _))
  rw [← rpow_add g.kpos] at left
  rw [← rpow_add g.kpos,← rpow_add g.kpos] at right
  exact (left.trans_lt (rpow_lt_rpow_of_exponent_lt g.base space)).trans_le right

end Ready

end LargeTransversals.Upper.Physical.CubeGain

end

end

section

noncomputable section

/-! # Short lists, restored to full rows in each of many rounds -/

namespace LargeTransversals.Upper.Physical.CubeGain

open Search Rate

variable {ξ c₀ v : ℝ} {k c B K M N r₀ Δ : ℕ}

/-- When short lists carry half the incidences we can afford many
separate chains on five rows. Each gains at least r₀/64 edges. -/
theorem Ready.short (q : Ready ξ c₀ k)
    (d : TableSize ξ k K M N r₀ Δ) (a : At ξ v k c B) :
    Repeated K M N r₀ Δ B (wide ξ v k) (high ξ v k) (r₀/64) ∧
      (high ξ v k:ℝ)^(loss ξ) * c < c₀ * ((r₀/64:ℕ):ℝ) * high ξ v k := by
  have g := q.large
  have pos := g.pos
  have top := g.small
  have lower := a.lo
  have upper := a.hi
  have mass := d.stock.mul d.degree g
  have width := q.width_hi a
  have ht : 0 ≤ v + 20 * loss ξ := by unfold loss; linarith
  have count := g.up_hi ht
  have fresh : 10000 * high ξ v k ≤ K := by
    apply ((g.constant 10000 (by decide)).mul count g).le d.stock g
    unfold sl η loss
    linarith only [upper,pos]
  have gap : LB k (r₀ / 64) (1 - 2 * loss ξ) := by
    refine d.row_degree.remove g (g.constant 64 (by decide)) (by decide) ?_ ?_
    · unfold sl η loss
      linarith only [pos]
    · unfold loss
      linarith only [top]
  have total : UB k (K+B) (1 + (1-ξ) - v + 3*η ξ) := by
    apply (g.own.1.shrink d.stock_hi).add a.dirt g <;>
      unfold sl <;> linarith only [upper,g.ηpos]
  refine ⟨⟨mass.pos g, (up_lo _ _).pos g, q.degree d a, ?_, q.dirty d a,
    ?_, ?_, Nat.mul_div_le _ _, ?_, fresh⟩, ?_⟩
  · apply ((g.constant 100 (by decide)).mul d.rows g).le mass g
    unfold sl η loss
    linarith only [pos]
  · have bound : 4096*(K+B)*wide ξ v k ≤ K*r₀ := by
      apply (((g.constant 4096 (by decide)).mul total g).mul width g).le
        (d.stock.mul d.row_degree g) g
      unfold sl η loss
      linarith only [pos]
    calc
      _ = 4096*(K+B)*wide ξ v k*Δ := by ring
      _ ≤ K*r₀*Δ := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  · apply (((g.constant 640 (by decide)).mul d.columns g).mul width g).le
      (mass.mul d.row_degree g) g
    unfold sl η loss
    linarith only [pos,upper]
  · apply (g.constant 5 (by decide)).le gap g
    unfold sl η loss
    linarith only [top]
  · have many : high ξ v k ≤ k := by have := d.stock_hi; omega
    apply q.gain a (up_lo _ _) many gap
    unfold η loss
    linarith only [pos]

end LargeTransversals.Upper.Physical.CubeGain

end

end

section

/-! # The two closing tests on one fixed missed block -/

namespace LargeTransversals.Upper.Physical.CubeGain
open Finset SimpleGraph

/-- The donor data permit any subset of attachments. In both closing
arguments here we use all available attachments. -/
def Closing (ξ : ℝ) (k : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W P J : Finset V} {m s L b T r₀ Δ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A} {x : V}
    (X : Receivers C H r₀ Δ) (e : Ear G D) (Z : Finset V → Finset V)
    (_cov : ∀ U ⊆ W, X.Cover W U (Z U) P J 0)
    (_inside : ∀ U ⊆ W, D ∪ e.verts ⊆ Z U)
    (_attached : ∀ U ⊆ W, ∀ h, Attached e (Z U) U (fun y => {y}) h)
    (_many : X.Many W) (d : G.Walk x x) (_base : d.support.toFinset = D)
    (_dj : D ⊆ J) (_cy : d.IsCycle),
    Rate.UB k (Fintype.card V) (2 + (1 - ξ)) →
    k ≤ 10^7 * circumference G J →
    k * circumference G J ≤ 10^7 * Fintype.card V →
    TableSize ξ k W.card (Table.rows X.E).card C.gates.card r₀ Δ → False

end LargeTransversals.Upper.Physical.CubeGain

end

section

noncomputable section

/-! # Width and number of the three-contact detours from long lists -/

namespace LargeTransversals.Upper.Physical.CubeGain
open Search Rate

variable {ξ c₀ v : ℝ} {k c B K M N r₀ Δ : ℕ}

/-- Only one wide interval per triple is required. The common block
bounds can therefore be used with no further choice of a sample. -/
theorem Ready.triple_size (q : Ready ξ c₀ k)
    (d : TableSize ξ k K M N r₀ Δ) (a : At ξ v k c B) :
    10000 * triples ξ k ≤ K ∧
      (triples ξ k:ℝ)^(loss ξ) * c <
        c₀ * ((wide ξ v k / 100 : ℕ) : ℝ) * triples ξ k := by
  have g := q.large
  have small := g.small
  have pos := g.pos
  have top : UB k (triples ξ k) (1-2*loss ξ) := down_hi _ _
  have count : 10000 * triples ξ k ≤ K := by
    apply ((g.constant 10000 (by decide)).mul top g).le d.stock g
    unfold sl η loss
    linarith only [pos]
  have count_low : LB k (triples ξ k) (1-2*loss ξ-sl ξ) :=
    g.down_lo (by unfold sl η loss; linarith only [small])
  have width : LB k (wide ξ v k / 100) (v+9*loss ξ) := by
    refine (up_lo _ _).remove g (g.constant 100 (by decide)) (by decide) ?_ ?_
    · unfold sl η loss
      linarith only [pos]
    · unfold loss
      linarith only [pos,a.lo]
  have cap : triples ξ k ≤ k := by have := d.stock_hi; omega
  refine ⟨count,q.gain a count_low cap width ?_⟩
  unfold sl η loss
  linarith only [pos]

end LargeTransversals.Upper.Physical.CubeGain

end

end

section

/-!
# Closing both branches on the same missed block

With all donor attachments protected, the five-row chains force
at least half the mass onto long lists. A single clean interval
then supplies each required triple. Both steps use the very same
protected subgraph and missed block.
-/

namespace LargeTransversals.Upper.Physical.CubeGain

open Finset Filter SimpleGraph

variable {ξ c₀ : ℝ} {k : ℕ}

theorem Ready.closing (q : Ready ξ c₀ k) (rail : Rail.Three (loss ξ) c₀) : Closing ξ k := by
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

/-- Uniform in all receiving tables, missed members and choices of v. -/
theorem eventually_closing (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, Closing ξ k := by
  obtain ⟨c₀,co,rail⟩ := Rail.three (loss ξ) (by unfold loss; positivity)
  filter_upwards [eventually_ready pos small co] with k q
  exact q.closing rail

end LargeTransversals.Upper.Physical.CubeGain

end
