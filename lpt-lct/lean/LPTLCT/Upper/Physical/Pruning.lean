module

public import LPTLCT.Upper.ArmEstimates
public import LPTLCT.Upper.Physical.Protect
public import LPTLCT.Upper.Physical.PruneTable

@[expose] public section

section

/-! # Rounding a quotient and estimating the base parameter -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Search

namespace Physical.Rate

variable {k n c : ℕ} {ξ u w : ℝ}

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

end Physical.Rate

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

variable {ξ : ℝ} {k s : ℕ}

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

end LargeTransversals.Upper.Physical.Rate.ClassCounts

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

open Search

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

open Search

lemma classLoss_pos (k : ℕ) : 0 < classLoss k := by unfold classLoss logK; positivity

end LargeTransversals.Upper.Physical

end

end
