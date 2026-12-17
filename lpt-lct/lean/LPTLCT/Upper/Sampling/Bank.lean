module

public import LPTLCT.Upper.Sampling.Quantile

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset Search

/-- One weighted choice for all gates, with separate bounds for the
anchor cost and the point loads at each gate. -/
def DrawOracle {I : Type} (k : ℕ) (Y : Finset ℕ) (N : ℕ) (P : ℕ → Finset ℕ)
    (d : I → ℕ → Draw) (ok : I → Prop) : Prop :=
  ∀ (u t : ℕ → ℕ → ℝ), (∀ y ∈ Y, ∀ i ∈ P y, 0 ≤ u y i) →
    (∀ y ∈ Y, ∀ x ∈ Iic N, 0 ≤ t y x) →
    ∃ i, ok i ∧ ∀ y ∈ Y,
      u y (d i y).anchor ≤ (1 + Atlas.tol k) * ((∑ p ∈ P y, u y p) / ((P y).card : ℝ)) ∧
      (∑ x ∈ Iic N, t y x * ind ((d i y).box.Has x)) ≤
        (∑ x ∈ Iic N, t y x) * Atlas.tol k

/-- A single sequence of states suffices for all unary bank tests. -/
def MakeBank : Prop :=
  ∀ {I : Type} {k j N : ℕ} {A : Panel j} {U Y : Finset ℕ} {P : ℕ → Finset ℕ}
    {d : I → ℕ → Draw} {ok : I → Prop},
    10 ≤ logK k → U.card ≤ k^3 → Y.card ≤ k^3 → N ≤ k^3 →
    (∀ y ∈ Y, P y ⊆ U) →
    (∀ y ∈ Y, 0 < (P y).card) →
    (∀ y ∈ Y, 1 / ((P y).card : ℝ) ≤ Atlas.tol k) →
    (∀ i ∈ U, i ≤ N) →
    (∀ i, ok i → ∀ y ∈ Y, (d i y).anchor ∈ P y) →
    (∀ i, ok i → ∀ y ∈ Y, (d i y).Valid A N) →
    DrawOracle k Y N P d ok →
    ∃ seq : Index k → I, (∀ s, ok (seq s)) ∧ Bank A U Y N P (fun y s => d (seq s) y)

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.BankMake
open Finset Search
open scoped Classical

variable {I : Type} {k N : ℕ} {Y : Finset ℕ} {P : ℕ → Finset ℕ}
  {d : I → ℕ → Draw} {ok : I → Prop}

abbrev Test := ℕ × (Finset ℕ ⊕ ℕ)

def tests (Y : Finset ℕ) (Q : Finset (Finset ℕ)) (N : ℕ) : Finset Test :=
  Y ×ˢ (Q.disjSum (Iic N))

def bad (d : I → ℕ → Draw) (i : I) (x : Test) : Prop :=
  Sum.elim (fun q => (d i x.1).anchor ∈ q) (fun p => (d i x.1).box.Has p) x.2

def limit (k : ℕ) (P : ℕ → Finset ℕ) (x : Test) : ℝ :=
  Sum.elim (fun q => (1 + Atlas.tol k) * share (P x.1) (fun p => p ∈ q))
    (fun _ => Atlas.tol k) x.2

private theorem tol_nonneg (k : ℕ) : 0 ≤ Atlas.tol k := by
  unfold Atlas.tol
  positivity

private theorem limit_nonneg (k : ℕ) (P : ℕ → Finset ℕ) (x : Test) : 0 ≤ limit k P x := by
  have h := tol_nonneg k
  rcases x with ⟨y,q|p⟩
  · exact mul_nonneg (add_nonneg zero_le_one h)
      (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _))
  exact h

/-- Swapping the two sums charges each query its uniform share of the parents. -/
private theorem expand (k : ℕ) (Q : Finset (Finset ℕ)) (V : Finset ℕ) (w : Finset ℕ → ℝ) :
    (1 + Atlas.tol k) * ((∑ p ∈ V, ∑ q ∈ Q, w q * ind (p ∈ q)) / (V.card : ℝ)) =
      ∑ q ∈ Q, w q * ((1 + Atlas.tol k) * share V (fun p => p ∈ q)) := by
  rw [sum_comm, div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  unfold share
  ring

/-- Feed the unary tests for every gate into the same weighted oracle call. -/
theorem weighted (oracle : DrawOracle k Y N P d ok) (Q : Finset (Finset ℕ)) (w : Test → ℝ)
    (hw : ∀ x ∈ tests Y Q N, 0 ≤ w x) :
    ∃ i, ok i ∧ (∑ x ∈ tests Y Q N, w x * ind (bad d i x)) ≤
        ∑ x ∈ tests Y Q N, w x * limit k P x := by
  let u (y p : ℕ) := ∑ q ∈ Q, w (y,.inl q) * ind (p ∈ q)
  let t (y x : ℕ) := w (y,.inr x)
  have hu : ∀ y ∈ Y, ∀ p ∈ P y, 0 ≤ u y p := by
    intro y hy p _
    exact sum_nonneg fun q hq => mul_nonneg
      (hw (y,.inl q) (mem_product.mpr ⟨hy,inl_mem_disjSum.mpr hq⟩)) (ind_nonneg _)
  have ht : ∀ y ∈ Y, ∀ x ∈ Iic N, 0 ≤ t y x :=
    fun y hy x hx => hw (y,.inr x) (mem_product.mpr ⟨hy,inr_mem_disjSum.mpr hx⟩)
  obtain ⟨i,hi,budget⟩ := oracle u t hu ht
  refine ⟨i,hi,?_⟩
  unfold tests
  rw [sum_product,sum_product]
  apply sum_le_sum
  intro y hy
  rw [sum_disjSum,sum_disjSum]
  obtain ⟨a,b⟩ := budget y hy
  unfold u at a
  rw [expand k Q (P y) (fun q => w (y,.inl q))] at a
  rw [sum_mul] at b
  exact add_le_add a b

private theorem share_le_one (V : Finset ℕ) (hV : 0 < V.card) (f : ℕ → Prop) :
    share V f ≤ 1 := by
  rw [share, div_le_iff₀ (Nat.cast_pos.mpr hV), one_mul]
  calc
    _ ≤ ∑ _ ∈ V, (1:ℝ) := sum_le_sum fun _ _ => ind_le_one _
    _ = _ := by simp

private theorem freq_le {f : Index k → Prop} {v : ℝ}
    (h : (Atlas.errors k f : ℝ) ≤ (panels k : ℝ) * v) :
    freq k f ≤ v := by
  rw [freq, div_le_iff₀ (Nat.cast_pos.mpr (panels_pos k)),mul_comm v]
  simpa only [Atlas.errors,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ind] using h

/-- A common table of tickets with both marginal guarantees. No independence
between the tickets at distinct gates is required here. -/
theorem tickets (sparse : Sparsify) (digits : 10 ≤ logK k) (Q : Finset (Finset ℕ))
    (small : Y.card * (Q.card + (Iic N).card) ≤ k^12)
    (positive : ∀ y ∈ Y, 0 < (P y).card) (oracle : DrawOracle k Y N P d ok) :
    ∃ seq : Index k → I, (∀ s, ok (seq s)) ∧
      (∀ y ∈ Y, ∀ q ∈ Q, freq k (fun s => (d (seq s) y).anchor ∈ q) ≤
          share (P y) (fun p => p ∈ q) + 2 * Atlas.tol k) ∧
      (∀ y ∈ Y, ∀ x ∈ Iic N, freq k (fun s => (d (seq s) y).box.Has x) ≤ 2 * Atlas.tol k) := by
  have count : (tests Y Q N).card ≤ k^12 := by
    rw [tests,card_product,card_disjSum]
    exact small
  obtain ⟨seq,valid,bound⟩ := sparse digits (tests Y Q N) count ok (bad d) (limit k P)
    (fun x _ => limit_nonneg k P x) (weighted oracle Q)
  refine ⟨seq,valid,?_,?_⟩
  · intro y hy q hq
    have h := freq_le (bound (y,.inl q) (mem_product.mpr ⟨hy,inl_mem_disjSum.mpr hq⟩))
    apply h.trans
    change (1 + Atlas.tol k) * share (P y) (fun p => p ∈ q) + Atlas.tol k ≤ _
    have room := mul_le_mul_of_nonneg_left
      (share_le_one (P y) (positive y hy) (fun p => p ∈ q)) (tol_nonneg k)
    linarith
  intro y hy x hx
  have h := freq_le (bound (y,.inr x) (mem_product.mpr ⟨hy,inr_mem_disjSum.mpr hx⟩))
  rw [two_mul]
  exact h

end LargeTransversals.Upper.Poly.BankMake

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset Search

/-- Simultaneously sample one sequence of valid states for the full bank.
Only points up to the final coordinate need an explicit load test. -/
theorem makeBank : MakeBank := by
  intro I k j N A U Y P d ok digits hU hY hN sub positive diagonal inside support valid oracle
  have small := queries_card A (ten_le_of_logK digits) hN hY hU
  obtain ⟨seq, hseq, test, load⟩ :=
    BankMake.tickets sparsify digits (queries A U N) small positive oracle
  refine ⟨seq,hseq,sub,positive,diagonal,inside,
    fun y hy s => support _ (hseq s) y hy,fun y hy s => valid _ (hseq s) y hy,test,?_⟩
  intro y hy x
  by_cases hx : x ≤ N
  · exact load y hy x (mem_Iic.mpr hx)
  have off (s : Index k) : ¬(d (seq s) y).box.Has x :=
    fun h => hx (h.2.trans (valid _ (hseq s) y hy).2.1)
  simp only [freq, ind_of_neg (off _), sum_const_zero, zero_div]
  unfold Atlas.tol
  positivity

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset Search

/-- The averages include the choice of partition. In the last estimate the
two new tickets are independent within the given partition. -/
structure Bank.Bounds {k j : ℕ} (atlas : Atlas k j) (Y : Finset ℕ) (N : ℕ)
    (d : Index k → ℕ → Index k → Draw) : Prop where
  point : ∀ y ∈ Y, ∀ t ≤ N,
    (∑ w, ∑ s, ind (Chain.Covers ((d w y s).chain (atlas w)) t)) / (panels k : ℝ)^2 ≤
      Atlas.pointFee k (j+1) - Atlas.tol k
  single : ∀ y ∈ Y,
    (∑ w, ∑ s, ind (¬Chain.Active ((d w y s).chain (atlas w)))) / (panels k : ℝ)^2 ≤
      Atlas.pairFee k (j+1) - Atlas.tol k
  pair : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    (∑ w, ∑ s, ∑ t, ind (¬Chain.Good ((d w y s).chain (atlas w))
      ((d w z t).chain (atlas w)))) / (panels k : ℝ)^3 ≤
      Atlas.pairFee k (j+1) - Atlas.tol k

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Filter Search

/-- Average of a real quantity over the old panel or a ticket. -/
def avg (k : ℕ) (f : Index k → ℝ) := (∑ i, f i) / (panels k : ℝ)

/-- Product frequency of two independent tickets. -/
def freq₂ (k : ℕ) (f : Index k → Index k → Prop) :=
  (∑ s, ∑ t, ind (f s t)) / (panels k : ℝ)^2

/-- Uniform mass of an event on the rectangular set of parent pairs. -/
def share₂ (S T : Finset ℕ) (f : ℕ → ℕ → Prop) :=
  (∑ i ∈ S, ∑ j ∈ T, ind (f i j)) / ((S.card : ℝ) * T.card)

variable {k : ℕ}

theorem avg_mono {f g : Index k → ℝ} (h : ∀ w, f w ≤ g w) : avg k f ≤ avg k g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem avg_const (k : ℕ) (c : ℝ) : avg k (fun _ => c) = c := by
  have big : (0:ℝ) < panels k := Nat.cast_pos.mpr (panels_pos k)
  rw [avg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ big.ne']

theorem avg_add (f g : Index k → ℝ) : avg k (fun i => f i + g i) = avg k f + avg k g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem freq₂_swap (k : ℕ) (f : Index k → Index k → Prop) :
    freq₂ k (fun s t => f t s) = freq₂ k f := by
  unfold freq₂
  rw [sum_comm]

theorem share₂_swap (S T : Finset ℕ) (f : ℕ → ℕ → Prop) :
    share₂ T S (fun i j => f j i) = share₂ S T f := by
  unfold share₂
  rw [sum_comm,mul_comm]

theorem freq₂_eq (k : ℕ) (f : Index k → Index k → Prop) :
    freq₂ k f = avg k (fun s => freq k (f s)) := by
  unfold freq₂ avg freq
  simp only [div_eq_mul_inv, ← sum_mul, pow_two, mul_inv, mul_assoc]

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Filter Search

/-! ## Accumulating the losses from the geometric and ticket tests -/

variable {k : ℕ}

theorem avg_freq (f : Index k → Index k → Prop) :
    (∑ w, ∑ s, ind (f w s)) / (panels k : ℝ)^2 = avg k (fun w => freq k (f w)) :=
  freq₂_eq k f

theorem avg_freq₂ (f : Index k → Index k → Index k → Prop) :
    (∑ w, ∑ s, ∑ t, ind (f w s t)) / (panels k : ℝ)^3 =
      avg k (fun w => freq₂ k (f w)) := by
  unfold avg freq₂
  simp only [div_eq_mul_inv,← sum_mul,show (panels k:ℝ)^3 = (panels k:ℝ)^2 * panels k by ring,
    mul_inv,mul_assoc]

theorem avg_allow {f g : Index k → ℝ} {a r : ℝ}
    (localBound : ∀ w, f w ≤ g w + r) (old : avg k g ≤ a) :
    avg k f ≤ a+r := by
  refine (avg_mono (f := f) (g := fun w => g w + r) localBound).trans ?_
  rw [avg_add,avg_const]
  exact add_le_add_left old r

private theorem tol_ge_zero (k : ℕ) : 0 ≤ Atlas.tol k := by
  unfold Atlas.tol
  positivity

theorem point_bill {j : ℕ} {f g : Index k → ℝ}
    (geom : ∀ w, f w ≤ g w + 2*Atlas.tol k)
    (old : avg k g ≤ Atlas.pointFee k j + 2 * Atlas.tol k) :
    avg k f ≤ Atlas.pointFee k (j+1) - Atlas.tol k := by
  refine (avg_allow geom old).trans ?_
  unfold Atlas.pointFee
  push_cast
  linarith only [tol_ge_zero k]

theorem single_bill {j : ℕ} {f b p : Index k → ℝ}
    (geom : ∀ w, f w ≤ b w + p w)
    (old : avg k b ≤ Atlas.pairFee k j + 2 * Atlas.tol k)
    (own : avg k p ≤ Atlas.pointFee k j + 2 * Atlas.tol k) :
    avg k f ≤ Atlas.pairFee k (j+1) - Atlas.tol k := by
  refine (avg_mono (f := f) (g := fun w => b w + p w) geom).trans ?_
  rw [avg_add]
  unfold Atlas.pairFee Atlas.pointFee at *
  push_cast
  linarith only [old,own,tol_ge_zero k,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (tol_ge_zero k)]

theorem pair_bill {j : ℕ} {f b x y u v : Index k → ℝ}
    (geom : ∀ w, f w ≤ b w + x w + y w + u w + v w + (8*(j:ℝ)+4)*Atlas.tol k)
    (old : avg k b ≤ Atlas.pairFee k j + Atlas.tol k + 4 * Atlas.tol k)
    (first : avg k x ≤ Atlas.pointFee k j + 2 * Atlas.tol k)
    (second : avg k y ≤ Atlas.pointFee k j + 2 * Atlas.tol k)
    (right : avg k u ≤ Atlas.pointFee k j + 4 * Atlas.tol k)
    (left : avg k v ≤ Atlas.pointFee k j + 4 * Atlas.tol k) :
    avg k f ≤ Atlas.pairFee k (j+1) - Atlas.tol k := by
  refine (avg_mono (f := f) (g := fun w => b w + x w + y w + u w + v w +
    (8*(j:ℝ)+4)*Atlas.tol k) geom).trans ?_
  rw [avg_add,avg_const,avg_add,avg_add,avg_add,avg_add]
  unfold Atlas.pairFee Atlas.pointFee at *
  push_cast
  linarith only [old,first,second,right,left,tol_ge_zero k,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (tol_ge_zero k)]

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Search
open scoped Classical

variable {k j N : ℕ} {A : Atlas k j} {U S T : Finset ℕ}

/-! ## Interchanging the old-panel sum and a finite average -/

theorem averaged_sum {I : Type} (s : Finset I) (f : I → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv,sum_mul]

/-- Counting errors by their indicator function. -/
theorem panel_sum (f : Index k → Prop) :
    (∑ w, ind (f w)) = (Atlas.errors k f : ℝ) := by
  unfold Atlas.errors ind
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Averaging a test over a fixed nonempty set of rows, before doing
the experiment on the new tickets, keeps the same common upper bound. -/
theorem panel_avg (sp : 0 < S.card) {F : Index k → ℕ → ℝ} {b : ℝ}
    (each : ∀ i ∈ S, (∑ w, F w i) ≤ b) :
    (∑ w, (∑ i ∈ S, F w i) / (S.card : ℝ)) ≤ b := by
  rw [averaged_sum,sum_comm,div_le_iff₀ (Nat.cast_pos.mpr sp)]
  calc
    _ ≤ ∑ _ ∈ S, b := sum_le_sum each
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- The addition of one exceptional coordinate to the averaged test costs
at most one full panel sum divided by the number of tested coordinates. -/
theorem panel_except (tp : 0 < T.card) (diag : 1 / (T.card : ℝ) ≤ Atlas.tol k)
    (i : ℕ) {F : Index k → ℕ → Prop} {b : ℝ} (hb : 0 ≤ b)
    (each : ∀ l ∈ T, i ≠ l → (Atlas.errors k (fun w => F w l) : ℝ) ≤ (panels k : ℝ)*b) :
    (∑ w, share T (F w)) ≤ (panels k : ℝ)*(b + Atlas.tol k) := by
  let m := (panels k : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have total (l : ℕ) (hl : l ∈ T) :
      (∑ w, ind (F w l)) ≤ m*b + if i = l then m else 0 := by
    by_cases e : i = l
    · rw [ite_eq_left e]
      have small : (∑ w, ind (F w l)) ≤ m := by
        calc
          _ ≤ ∑ _ : Index k, (1 : ℝ) := sum_le_sum fun _ _ => ind_le_one _
          _ = _ := by simp [Index,m]
      exact small.trans (le_add_of_nonneg_left (mul_nonneg hm hb))
    rw [ite_eq_right e,add_zero,panel_sum]
    exact each l hl e
  unfold share
  rw [averaged_sum,sum_comm]
  have one : (∑ l ∈ T, if i = l then m else 0) ≤ m := by
    rw [sum_ite_eq]
    split
    · exact le_rfl
    exact hm
  calc
    _ ≤ (∑ l ∈ T, (m*b + if i = l then m else 0)) / (T.card : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum total) (Nat.cast_nonneg _)
    _ ≤ ((T.card : ℝ) * (m*b) + m) / (T.card : ℝ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)
    _ = m*b + m*(1 / (T.card : ℝ)) := by
      have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr tp
      field_simp
    _ ≤ m*b + m*Atlas.tol k := by gcongr
    _ = _ := (mul_add _ _ _).symm

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Search
open scoped Classical

variable {k j N : ℕ} {A : Atlas k j} {U S T : Finset ℕ}

/-!
## Error bounds averaged over the old panels

The sets of eligible parents stay fixed while the panel varies. The
old point estimate therefore applies to every parent and every pair of
parents, even on the diagonal. For compatibility the diagonal is charged
separately, costing at most one tolerance.
-/

private theorem one_test (sp : 0 < S.card) {F : Index k → ℕ → Prop} {b : ℝ}
    (each : ∀ i ∈ S, (Atlas.errors k (fun w => F w i) : ℝ) ≤ (panels k : ℝ)*b) :
    avg k (fun w => share S (F w)) ≤ b := by
  rw [avg,div_le_iff₀ (Nat.cast_pos.mpr (panels_pos k)),mul_comm]
  apply panel_avg (F := fun w i => ind (F w i)) sp
  intro i hi
  rw [panel_sum]
  exact each _ hi

private theorem two_test (sp : 0 < S.card) {F : Index k → ℕ → ℕ → Prop} {b : ℝ}
    (each : ∀ i ∈ S, (∑ w, share T (F w i)) ≤ (panels k : ℝ)*b) :
    avg k (fun w => share₂ S T (F w)) ≤ b := by
  have flat (w : Index k) :
      share₂ S T (F w) = (∑ i ∈ S, share T (F w i)) / (S.card : ℝ) := by
    unfold share₂ share
    rw [averaged_sum]
    simp only [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm (T.card : ℝ)⁻¹ (S.card : ℝ)⁻¹]
  simp_rw [flat]
  rw [avg,div_le_iff₀ (Nat.cast_pos.mpr (panels_pos k)),mul_comm]
  exact panel_avg sp each

theorem panel_point (old : A.Regular U N) (hs : S ⊆ U) (sp : 0 < S.card) {x : ℕ} (hx : x ≤ N) :
    avg k (fun w => share S (fun i => (A w).Covers i x)) ≤ Atlas.pointFee k j :=
  one_test sp fun i hi => old.point i (hs hi) x hx

theorem panel_single (old : A.Regular U N) (hs : S ⊆ U) (sp : 0 < S.card) :
    avg k (fun w => share S (fun i => ¬ (A w).Active ((A w).group i))) ≤ Atlas.pairFee k j :=
  one_test sp fun i hi => old.single i (hs hi)

theorem panel_own (old : A.Regular U N) (hs : S ⊆ U) (sp : 0 < S.card)
    (bound : ∀ i ∈ U, i ≤ N) :
    avg k (fun w => share S (fun i => (A w).Covers i i)) ≤ Atlas.pointFee k j :=
  one_test sp fun i hi => old.point i (hs hi) i (bound i (hs hi))

theorem panel_pair (old : A.Regular U N) (hs : S ⊆ U) (ht : T ⊆ U)
    (sp : 0 < S.card) (tp : 0 < T.card) (diag : 1 / (T.card : ℝ) ≤ Atlas.tol k) :
    avg k (fun w => share₂ S T (fun i l => ¬ (A w).Good i l)) ≤
      Atlas.pairFee k j + Atlas.tol k := by
  apply two_test sp
  intro i hi
  apply panel_except tp diag i
  · unfold Atlas.pairFee Atlas.tol
    positivity
  exact fun l hl neq => old.pair i (hs hi) l (ht hl) neq

theorem panel_cross (old : A.Regular U N) (hs : S ⊆ U) (ht : T ⊆ U)
    (sp : 0 < S.card) (tp : 0 < T.card) (bound : ∀ i ∈ U, i ≤ N) :
    avg k (fun w => share₂ S T (fun i l => (A w).Covers i l)) ≤ Atlas.pointFee k j := by
  apply two_test sp
  intro i hi
  apply panel_avg (F := fun w l => ind ((A w).Covers i l)) tp
  intro l hl
  rw [panel_sum]
  exact old.point i (hs hi) l (bound l (ht hl))

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

/-!
# Reading event probabilities from the anchor tests

The bank tests membership in actual sets of old rows. Its support
property allows us to remove the ambient-set guard in each test.
These comparisons hold inside one fixed old panel.
-/

namespace LargeTransversals.Upper.Poly.Bank

open Finset
open scoped Classical

variable {k j N : ℕ} {A : Panel j} {U Y : Finset ℕ} {P : ℕ → Finset ℕ}
    {d : ℕ → Index k → Draw} {y z x : ℕ}

theorem test_event (h : Bank A U Y N P d) (hy : y ∈ Y)
    (f : ℕ → Prop) [DecidablePred f] (q : U.filter f ∈ queries A U N) :
    freq k (fun s => f (d y s).anchor) ≤ share (P y) f + 2 * Atlas.tol k := by
  have he (i : ℕ) (mem : i ∈ P y) : ind (i ∈ U.filter f) = ind (f i) :=
    congrArg ind (propext ((mem_filter (s := U) (p := f) (a := i)).trans
      (and_iff_right (h.sub _ hy mem))))
  have eq : freq k (fun s => (d y s).anchor ∈ U.filter f) =
      freq k (fun s => f (d y s).anchor) :=
    congrArg (fun v : ℝ => v / (panels k : ℝ))
      (sum_congr rfl fun s _ => he _ (h.support y hy s))
  have same : share (P y) (fun i => i ∈ U.filter f) = share (P y) f :=
    congrArg (fun v : ℝ => v / ((P y).card : ℝ)) (sum_congr rfl he)
  rw [← eq, ← same]
  exact h.test _ hy _ q

theorem has_query_point (hx : x ≤ N) :
    U.filter (fun i => A.Covers i x) ∈ queries A U N :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨x,mem_Iic.mpr hx,rfl⟩))))

theorem has_query_single :
    U.filter (fun i => ¬ A.Active (A.group i)) ∈ queries A U N :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_insert_self _ _))))

theorem has_query_self :
    U.filter (fun i => A.Covers i i) ∈ queries A U N :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))))

theorem has_query_bad_left (hx : x ∈ U) :
    U.filter (fun i => ¬ A.Good i x) ∈ queries A U N :=
  mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)))

theorem has_query_bad_right (hx : x ∈ U) :
    U.filter (fun i => ¬ A.Good x i) ∈ queries A U N :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩))

theorem has_query_cover_right (hx : x ∈ U) :
    U.filter (fun i => A.Covers x i) ∈ queries A U N :=
  mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)

variable (h : Bank A U Y N P d)
include h

theorem query_point (hy : y ∈ Y) (hx : x ≤ N) :
    freq k (fun s => A.Covers (d y s).anchor x) ≤
      share (P y) (fun i => A.Covers i x) + 2 * Atlas.tol k :=
  h.test_event hy _ (has_query_point hx)

theorem query_single (hy : y ∈ Y) :
    freq k (fun s => ¬ A.Active (A.group (d y s).anchor)) ≤
      share (P y) (fun i => ¬ A.Active (A.group i)) + 2 * Atlas.tol k :=
  h.test_event hy _ has_query_single

theorem query_own (hy : y ∈ Y) :
    freq k (fun s => A.Covers (d y s).anchor (d y s).anchor) ≤
      share (P y) (fun i => A.Covers i i) + 2 * Atlas.tol k :=
  h.test_event hy _ has_query_self

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

/-!
# Two independent tickets in a fixed panel

Fix the first ticket and replace the other ticket by a uniform old row.
Interchange the finite averages and repeat. Each replacement costs two
tolerances. No disjointness between the parent lists is required.
-/

namespace LargeTransversals.Upper.Poly.Bank

open Finset
open scoped Classical

variable {k j N : ℕ} {A : Panel j} {U Y : Finset ℕ} {P : ℕ → Finset ℕ}
    {d : ℕ → Index k → Draw} {y z : ℕ}

private theorem avg_share (T : Finset ℕ) (f : Index k → ℕ → Prop) :
    avg k (fun s => share T (f s)) =
      (∑ l ∈ T, freq k (fun s => f s l)) / (T.card : ℝ) := by
  unfold avg share freq
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

private theorem avg_column (S T : Finset ℕ) (f : ℕ → ℕ → Prop) :
    (∑ l ∈ T, share S (fun i => f i l)) / (T.card : ℝ) = share₂ S T f := by
  unfold share share₂
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv, mul_assoc]
  rw [sum_comm]

private theorem avg_with_error (T : Finset ℕ) (pos : 0 < T.card)
    (f g : ℕ → ℝ) (c : ℝ) (le : ∀ j ∈ T, f j ≤ g j + c) :
    (∑ l ∈ T, f l) / (T.card : ℝ) ≤ (∑ l ∈ T, g l) / (T.card : ℝ) + c := by
  have positive : 0 < (T.card : ℝ) := Nat.cast_pos.mpr pos
  refine (div_le_div_of_nonneg_right (sum_le_sum le) positive.le).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ positive.ne']

variable (h : Bank A U Y N P d)
include h

/-- A two-coordinate event whose sections are among the old-panel tests. -/
theorem test_pair (hy : y ∈ Y) (hz : z ∈ Y) (f : ℕ → ℕ → Prop) [∀ i j, Decidable (f i j)]
    (left : ∀ l ∈ U, U.filter (fun i => f i l) ∈ queries A U N)
    (right : ∀ i ∈ U, U.filter (fun l => f i l) ∈ queries A U N) :
    freq₂ k (fun s t => f (d y s).anchor (d z t).anchor) ≤
      share₂ (P y) (P z) f + 4 * Atlas.tol k := by
  let a := fun s => (d y s).anchor
  let b := fun t => (d z t).anchor
  have first (s : Index k) :
      freq k (fun t => f (a s) (b t)) ≤
        share (P z) (fun l => f (a s) l) + 2 * Atlas.tol k :=
    h.test_event hz _ (right _ (h.sub y hy (h.support y hy s)))
  have second (l : ℕ) (hl : l ∈ P z) :
      freq k (fun s => f (a s) l) ≤
        share (P y) (fun i => f i l) + 2 * Atlas.tol k :=
    h.test_event hy _ (left _ (h.sub z hz hl))
  have other := avg_with_error (P z) (h.positive z hz)
    (fun l => freq k (fun s => f (a s) l))
    (fun l => share (P y) (fun i => f i l)) (2 * Atlas.tol k) second
  rw [avg_column] at other
  have step := avg_mono first
  rw [avg_add, avg_const, avg_share (P z) (fun s l => f (a s) l)] at step
  rw [freq₂_eq]
  exact step.trans ((add_le_add other (le_refl (2*Atlas.tol k))).trans_eq (by ring))

theorem query_pair (hy : y ∈ Y) (hz : z ∈ Y) :
    freq₂ k (fun s t => ¬ A.Good (d y s).anchor (d z t).anchor) ≤
      share₂ (P y) (P z) (fun i l => ¬ A.Good i l) + 4 * Atlas.tol k :=
  h.test_pair hy hz (fun i l => ¬ A.Good i l)
    (fun _ hl => has_query_bad_left (A := A) (N := N) hl)
    (fun _ hi => has_query_bad_right (A := A) (N := N) hi)

theorem query_cross (hy : y ∈ Y) (hz : z ∈ Y) :
    freq₂ k (fun s t => A.Covers (d y s).anchor (d z t).anchor) ≤
      share₂ (P y) (P z) (fun i l => A.Covers i l) + 4 * Atlas.tol k :=
  h.test_pair hy hz (fun i l => A.Covers i l)
    (fun l hl => has_query_point (A := A) (U := U) (h.inside l hl))
    (fun _ hi => has_query_cover_right (A := A) (N := N) hi)

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Filter Search

/-! ## Old estimates under independently selected tickets

For each event first compare the actual anchor choices to uniform
parent choices in the same panel. The latter average across panels
is controlled by the old estimates for each individual parent or pair.
-/

variable {k j N x y z : ℕ} {atlas : Atlas k j} {U Y : Finset ℕ}
    {P : ℕ → Finset ℕ} {d : Index k → ℕ → Index k → Draw}
    (old : atlas.Regular U N) (banks : ∀ w, Bank (atlas w) U Y N P (d w))

/-- Only the parent lists and the ticket laws are read at this stage.
The index used for bounds independent of the panel is arbitrary. -/
private def reference (k : ℕ) : Index k := ⟨0,panels_pos k⟩

include old banks

theorem transfer_point (hy : y ∈ Y) (hx : x ≤ N) :
    avg k (fun w => freq k (fun s => (atlas w).Covers (d w y s).anchor x)) ≤
      Atlas.pointFee k j + 2*Atlas.tol k :=
  avg_allow (fun w => (banks w).query_point hy hx)
    (panel_point old ((banks (reference k)).sub y hy) ((banks (reference k)).positive y hy) hx)

theorem transfer_single (hy : y ∈ Y) :
    avg k (fun w => freq k (fun s => ¬(atlas w).Active ((atlas w).group (d w y s).anchor))) ≤
      Atlas.pairFee k j + 2*Atlas.tol k :=
  avg_allow (fun w => (banks w).query_single hy)
    (panel_single old ((banks (reference k)).sub y hy) ((banks (reference k)).positive y hy))

theorem transfer_own (hy : y ∈ Y) :
    avg k (fun w => freq k (fun s =>
      (atlas w).Covers (d w y s).anchor (d w y s).anchor)) ≤
      Atlas.pointFee k j + 2*Atlas.tol k :=
  avg_allow (fun w => (banks w).query_own hy)
    (panel_own old ((banks (reference k)).sub y hy)
      ((banks (reference k)).positive y hy) (banks (reference k)).inside)

theorem transfer_pair (hy : y ∈ Y) (hz : z ∈ Y) :
    avg k (fun w => freq₂ k (fun s t =>
      ¬(atlas w).Good (d w y s).anchor (d w z t).anchor)) ≤
      Atlas.pairFee k j + Atlas.tol k + 4*Atlas.tol k := by
  have h := banks (reference k)
  exact avg_allow (fun w => (banks w).query_pair hy hz)
    (panel_pair old (h.sub y hy) (h.sub z hz) (h.positive y hy)
      (h.positive z hz) (h.diagonal z hz))

theorem transfer_cross (hy : y ∈ Y) (hz : z ∈ Y) :
    avg k (fun w => freq₂ k (fun s t =>
      (atlas w).Covers (d w y s).anchor (d w z t).anchor)) ≤
      Atlas.pointFee k j + 4*Atlas.tol k := by
  have h := banks (reference k)
  exact avg_allow (fun w => (banks w).query_cross hy hz)
    (panel_cross old (h.sub y hy) (h.sub z hz) (h.positive y hy)
      (h.positive z hz) h.inside)

theorem transfer_reverse (hy : y ∈ Y) (hz : z ∈ Y) :
    avg k (fun w => freq₂ k (fun s t =>
      (atlas w).Covers (d w z t).anchor (d w y s).anchor)) ≤
      Atlas.pointFee k j + 4*Atlas.tol k := by
  refine le_trans (avg_mono ?_) (transfer_cross old banks hz hy)
  intro w
  exact (freq₂_swap k (fun t s =>
    (atlas w).Covers (d w z t).anchor (d w y s).anchor)).le

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

/-!
# Geometric failure tests for one or two new intervals

The new interval avoids the endpoints of its own older chain. To test
it against another chain, check the endpoints of that chain and the
coverage of the new anchor. For the two new intervals it suffices to
test each lower endpoint against the opposite interval.
-/

namespace LargeTransversals.Upper.Poly.Bank
open Finset Cube.Hull

variable {j N x : ℕ} {A : Panel j} {a b : Draw}

private theorem apart_of_miss {I J : Interval} (hx : I.Has x)
    (base : ¬ J.Has x) (lo : ¬ I.Has J.lo) (hi : ¬ I.Has J.hi) : I.Apart J := by
  unfold Interval.Has at *
  unfold Interval.Apart Interval.Before
  omega

private theorem chain_separated (ha : a.Valid A N) (base : ¬ A.Covers b.anchor a.anchor)
    (ends : ∀ i, ¬ a.box.Has (A.zone (A.group b.anchor) i).lo ∧
                  ¬ a.box.Has (A.zone (A.group b.anchor) i).hi)
    (i : Fin j) : a.box.Apart (A.zone (A.group b.anchor) i) :=
  apart_of_miss ha.1 (fun h => base ⟨i,h⟩) (ends i).1 (ends i).2

theorem chain_point (a : Draw) (A : Panel j) (x : ℕ) :
    ind (Chain.Covers (a.chain A) x) ≤ ind (A.Covers a.anchor x) + ind (a.box.Has x) := by
  by_cases hit : Chain.Covers (a.chain A) x
  · rw [ind_of_pos hit]
    obtain ⟨i,hi⟩ := hit
    cases i using Fin.cases with
    | zero =>
      rw [ind_of_pos (show a.box.Has x from hi)]
      exact le_add_of_nonneg_left (ind_nonneg _)
    | succ i =>
      rw [ind_of_pos (show A.Covers a.anchor x from ⟨i,hi⟩)]
      exact le_add_of_nonneg_right (ind_nonneg _)
  · rw [ind_of_neg hit]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)

private theorem active (ha : a.Valid A N) (old : A.Active (A.group a.anchor))
    (base : ¬ A.Covers a.anchor a.anchor) : Chain.Active (a.chain A) := by
  intro i r h
  cases i using Fin.cases <;> cases r using Fin.cases
  · exact (h rfl).elim
  · exact chain_separated ha base ha.2.2 _
  · exact (chain_separated ha base ha.2.2 _).symm
  · exact old _ _ (fun e => h (congrArg Fin.succ e))

theorem chain_single (ha : a.Valid A N) :
    ind (¬ Chain.Active (a.chain A)) ≤
      ind (¬ A.Active (A.group a.anchor)) + ind (A.Covers a.anchor a.anchor) := by
  by_cases old : A.Active (A.group a.anchor)
  · rw [ind_of_neg (not_not.mpr old),zero_add]
    by_cases own : A.Covers a.anchor a.anchor
    · rw [ind_of_pos own]
      exact ind_le_one _
    · rw [ind_of_neg (not_not.mpr (active ha old own))]
      exact ind_nonneg _
  · rw [ind_of_pos old]
    exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))

/-- Endpoints tested by the first draw, keeping the second draw fixed. -/
def endCost (A : Panel j) (a b : Draw) : ℝ :=
  (∑ i, (ind (a.box.Has (A.zone (A.group b.anchor) i).lo) +
         ind (a.box.Has (A.zone (A.group b.anchor) i).hi))) +
    ind (a.box.Has b.box.lo)

private theorem endCost_nonneg (A : Panel j) (a b : Draw) : 0 ≤ endCost A a b :=
  add_nonneg (sum_nonneg fun _ _ => add_nonneg (ind_nonneg _) (ind_nonneg _))
    (ind_nonneg _)

private theorem endCost_clear (h : endCost A a b < 1) :
    (∀ i, ¬ a.box.Has (A.zone (A.group b.anchor) i).lo ∧
          ¬ a.box.Has (A.zone (A.group b.anchor) i).hi) ∧ ¬ a.box.Has b.box.lo := by
  unfold endCost at h
  constructor
  · intro i
    have low : ind (a.box.Has (A.zone (A.group b.anchor) i).lo) +
        ind (a.box.Has (A.zone (A.group b.anchor) i).hi) < 1 :=
      (single_le_sum (f := fun r => ind (a.box.Has (A.zone (A.group b.anchor) r).lo) +
        ind (a.box.Has (A.zone (A.group b.anchor) r).hi))
        (fun _ _ => add_nonneg (ind_nonneg _) (ind_nonneg _))
        (mem_univ i)).trans_lt ((le_add_of_nonneg_right (ind_nonneg (a.box.Has b.box.lo))).trans_lt h)
    constructor
    · intro hit
      rw [ind_of_pos hit] at low
      exact low.not_ge (le_add_of_nonneg_right (ind_nonneg _))
    · intro hit
      rw [ind_of_pos hit] at low
      exact low.not_ge (le_add_of_nonneg_left (ind_nonneg _))
  · intro hit
    rw [ind_of_pos hit] at h
    exact h.not_ge (le_add_of_nonneg_left
      (sum_nonneg fun _ _ => add_nonneg (ind_nonneg _) (ind_nonneg _)))

private theorem good (ha : a.Valid A N) (hb : b.Valid A N)
    (old : A.Good a.anchor b.anchor)
    (aa : ¬ A.Covers a.anchor a.anchor) (bb : ¬ A.Covers b.anchor b.anchor)
    (ab : ¬ A.Covers a.anchor b.anchor) (ba : ¬ A.Covers b.anchor a.anchor)
    (fee : endCost A a b < 1) (fee' : endCost A b a < 1) :
    Chain.Good (a.chain A) (b.chain A) := by
  obtain ⟨ends,lo⟩ := endCost_clear fee
  obtain ⟨ends',lo'⟩ := endCost_clear fee'
  refine ⟨active ha old.1 aa,active hb old.2.1 bb,?_⟩
  intro i r
  cases i using Fin.cases <;> cases r using Fin.cases
  · change a.box.Apart b.box
    unfold Interval.Has at lo lo'
    unfold Interval.Apart Interval.Before
    omega
  · exact chain_separated ha ba ends _
  · exact (chain_separated hb ab ends' _).symm
  · exact old.2.2 _ _

private theorem failed_test {p q r s t z : Prop} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (pass : ¬p → ¬q → ¬r → ¬s → ¬t → c < 1 → d < 1 → z) :
    ind (¬z) ≤ ind p + ind q + ind r + ind s + ind t + c + d := by
  have hp := ind_nonneg p
  have hq := ind_nonneg q
  have hr := ind_nonneg r
  have hs := ind_nonneg s
  have ht := ind_nonneg t
  by_cases ok : z
  · rw [ind_of_neg (not_not.mpr ok)]
    linarith
  rw [ind_of_pos ok]
  by_contra! low
  apply ok
  apply pass
  · intro h
    linarith [ind_of_pos h]
  · intro h
    linarith [ind_of_pos h]
  · intro h
    linarith [ind_of_pos h]
  · intro h
    linarith [ind_of_pos h]
  · intro h
    linarith [ind_of_pos h]
  · linarith
  · linarith

/-- The previous two-chain test is charged just once, including
the internal validity of both older chains. -/
theorem chain_pair (ha : a.Valid A N) (hb : b.Valid A N) :
    ind (¬ Chain.Good (a.chain A) (b.chain A)) ≤
      ind (¬ A.Good a.anchor b.anchor) +
      ind (A.Covers a.anchor a.anchor) + ind (A.Covers b.anchor b.anchor) +
      ind (A.Covers a.anchor b.anchor) + ind (A.Covers b.anchor a.anchor) +
      endCost A a b + endCost A b a :=
  failed_test (endCost_nonneg _ _ _) (endCost_nonneg _ _ _)
    (fun h => good ha hb (not_not.mp h))

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

/-!
# Averaging the geometric tests at a fixed old panel

The average cost of the endpoints of a fixed second draw is at most
`(4j+2) tol`. Interchanging the tickets gives the corresponding estimate
for the other direction without any uniformity assumption on the draws.
-/

namespace LargeTransversals.Upper.Poly.Bank
open Finset

variable {k j N x y z : ℕ} {A : Panel j} {U Y : Finset ℕ}
    {P : ℕ → Finset ℕ} {d : ℕ → Index k → Draw}

private theorem avg_indices (f : Index k → Fin j → ℝ) :
    avg k (fun s => ∑ i, f s i) = ∑ i, avg k (fun s => f s i) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

private theorem swap_avg (f : Index k → Index k → ℝ) :
    avg k (fun s => avg k (fun t => f s t)) =
      avg k (fun t => avg k (fun s => f s t)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

variable (h : Bank A U Y N P d)
include h

private theorem one_direction (hy : y ∈ Y) (b : Draw) :
    avg k (fun s => endCost A (d y s) b) ≤ (4*(j:ℝ)+2) * Atlas.tol k := by
  unfold endCost
  rw [avg_add,avg_indices]
  calc
    _ ≤ (∑ _ : Fin j, (2*Atlas.tol k + 2*Atlas.tol k)) + 2*Atlas.tol k := by
      refine add_le_add (sum_le_sum fun i _ => ?_) (h.load _ hy b.box.lo)
      rw [avg_add]
      exact add_le_add (h.load y hy (A.zone (A.group b.anchor) i).lo)
        (h.load y hy (A.zone (A.group b.anchor) i).hi)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

private theorem endCost_avg (hy : y ∈ Y) (hz : z ∈ Y) :
    avg k (fun s => avg k (fun t => endCost A (d y s) (d z t))) +
      avg k (fun s => avg k (fun t => endCost A (d z t) (d y s))) ≤
        (8*(j:ℝ)+4) * Atlas.tol k := by
  rw [swap_avg (fun s t => endCost A (d y s) (d z t))]
  calc
    _ ≤ avg k (fun _ => (4*(j:ℝ)+2)*Atlas.tol k) +
          avg k (fun _ => (4*(j:ℝ)+2)*Atlas.tol k) :=
      add_le_add (avg_mono fun t => one_direction h hy (d z t))
        (avg_mono fun s => one_direction h hz (d y s))
    _ = _ := by rw [avg_const]; ring

theorem geo_point (hy : y ∈ Y) (x : ℕ) :
    freq k (fun s => Chain.Covers ((d y s).chain A) x) ≤
      freq k (fun s => A.Covers (d y s).anchor x) + 2 * Atlas.tol k := by
  calc
    _ ≤ avg k (fun s => ind (A.Covers (d y s).anchor x) + ind ((d y s).box.Has x)) :=
      avg_mono fun s => chain_point (d y s) A x
    _ ≤ _ := by
      rw [avg_add]
      exact add_le_add le_rfl (h.load _ hy x)

theorem geo_single (hy : y ∈ Y) :
    freq k (fun s => ¬Chain.Active ((d y s).chain A)) ≤
      freq k (fun s => ¬A.Active (A.group (d y s).anchor)) +
      freq k (fun s => A.Covers (d y s).anchor (d y s).anchor) := by
  calc
    _ ≤ avg k (fun s => ind (¬A.Active (A.group (d y s).anchor)) +
          ind (A.Covers (d y s).anchor (d y s).anchor)) :=
      avg_mono fun s => chain_single (h.valid _ hy s)
    _ = _ := by rw [avg_add]; rfl

theorem geo_pair (hy : y ∈ Y) (hz : z ∈ Y) :
    freq₂ k (fun s t => ¬Chain.Good ((d y s).chain A) ((d z t).chain A)) ≤
      freq₂ k (fun s t => ¬A.Good (d y s).anchor (d z t).anchor) +
      freq k (fun s => A.Covers (d y s).anchor (d y s).anchor) +
      freq k (fun t => A.Covers (d z t).anchor (d z t).anchor) +
      freq₂ k (fun s t => A.Covers (d y s).anchor (d z t).anchor) +
      freq₂ k (fun s t => A.Covers (d z t).anchor (d y s).anchor) +
      (8*(j:ℝ)+4)*Atlas.tol k := by
  calc
    _ ≤ avg k (fun s => avg k (fun t =>
          ind (¬A.Good (d y s).anchor (d z t).anchor) +
          ind (A.Covers (d y s).anchor (d y s).anchor) +
          ind (A.Covers (d z t).anchor (d z t).anchor) +
          ind (A.Covers (d y s).anchor (d z t).anchor) +
          ind (A.Covers (d z t).anchor (d y s).anchor) +
          endCost A (d y s) (d z t) + endCost A (d z t) (d y s))) := by
      rw [freq₂_eq]
      exact avg_mono fun s => avg_mono fun t =>
        chain_pair (h.valid _ hy s) (h.valid _ hz t)
    _ ≤ _ := by
      simp only [avg_add,avg_const,freq₂_eq]
      rw [add_assoc]
      exact add_le_add le_rfl (endCost_avg h hy hz)

end LargeTransversals.Upper.Poly.Bank

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Bank
open Finset Filter Search

/-! ## The ticket estimates after one more generation

The quantities in the conclusion leave one tolerance available for
selecting the new panels. The diagonal case for old anchors has already
been charged before the geometric comparisons.
-/

variable {k j N : ℕ} {atlas : Atlas k j} {U Y : Finset ℕ}
    {P : ℕ → Finset ℕ} {d : Index k → ℕ → Index k → Draw}

/-- The inequalities use the bank estimates for each old panel separately.
No regularity of the particular bank chosen at a different panel is needed. -/
theorem bounds_all (old : atlas.Regular U N)
    (banks : ∀ w, Bank (atlas w) U Y N P (d w)) : Bounds atlas Y N d := by
  constructor
  · intro y hy x hx
    rw [avg_freq]
    exact point_bill (fun w => (banks w).geo_point hy x) (transfer_point old banks hy hx)
  · intro y hy
    rw [avg_freq]
    exact single_bill (fun w => (banks w).geo_single hy)
      (transfer_single old banks hy) (transfer_own old banks hy)
  · intro y hy z hz _
    rw [avg_freq₂]
    exact pair_bill (fun w => (banks w).geo_pair hy hz) (transfer_pair old banks hy hz)
      (transfer_own old banks hy) (transfer_own old banks hz)
      (transfer_cross old banks hy hz) (transfer_reverse old banks hy hz)

/-- The version used in the panel renewal. -/
theorem bounds (_regular : Regular k) (_big : 10 ≤ logK k) (_depth : j ≤ rounds k)
    (old : atlas.Regular U N) (banks : ∀ w, Bank (atlas w) U Y N P (d w)) :
    Bounds atlas Y N d :=
  bounds_all old banks

end LargeTransversals.Upper.Poly.Bank

end

end
