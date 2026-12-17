module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Closing.Estimate

@[expose] public section

section

noncomputable section

/-!
# A missed member for each donor and its untouched spokes

Only the ear, its labels, the donor's extended start and its private cut
are paid for when the member is chosen.  The same member and the same
maximal missed block then work for every subset of the untouched spokes.
-/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Search Rate
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P J U : Finset V} {m s k : ℕ} {ξ : ℝ}
    {R : Field G F D m s (logK k)} {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

lemma donor_width_small (large : Rate.Large ξ k) : 10000 * width ξ k ≤ k := by
  have nonneg : 0 ≤ 1-ξ+2*gain ξ := by
    unfold gain
    linarith only [large.small]
  have ub : UB k (width ξ k) (1-ξ+2*gain ξ+sl ξ) := large.up_hi nonneg
  apply ((large.constant 10000 (by decide)).mul ub large).le large.own.2 large
  unfold sl η gain
  linarith only [large.pos]

lemma donor_labels_small (large : Rate.Large ξ k) (lev : Level ξ k m s R) (d : Donor C) :
    10000*d.W.card ≤ k :=
  (Nat.mul_le_mul (Protect.log_large large) (d.candidate_bound.trans
    (Nat.div_le_self _ _))).trans lev.small

/-- The member avoiding the protected part of this donor. -/
theorem choose_avoid (large : Rate.Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (d : Donor C) : ∃ P ∈ F, Avoids d P := by
  have ear := d.cheap
  have cut : 10000*h F D (R.row d.i).cut ≤ τ F :=
    (Nat.mul_le_mul_right _ (Protect.log_large large)).trans (R.row d.i).small
  have start : 10000*h F D (R.row d.i).J ≤ τ F :=
    (Nat.mul_le_mul_right _ (Protect.log_power large)).trans (R.row d.i).short
  rw [gl.tau] at ear cut start
  have route := Protect.remove_weight (Protect.log_power large) (donor_width_small large) ear
  have stock := donor_labels_small large lev d
  have labels := h_le_card F D d.W
  let Y := d.ear.verts ∪ d.W ∪ (R.row d.i).J ∪ (R.row d.i).cut
  have count : h F D Y ≤ h F D d.ear.verts + h F D d.W + h F D (R.row d.i).J +
      h F D (R.row d.i).cut := by
    apply (h_union_le _ _ _ _).trans
    apply Nat.add_le_add_right
    apply (h_union_le _ _ _ _).trans
    exact Nat.add_le_add_right (h_union_le _ _ _ _) _
  have split := h_split F ∅ D Y
  rw [empty_union] at split
  have small : h F ∅ (D ∪ Y) < τ F := by
    rw [gl.tau]
    have := gl.cheap
    have := gl.big
    omega
  obtain ⟨P,hp,free⟩ := exists_missed_of_h_lt small
  simp only [Y,Finset.disjoint_union_right] at free
  obtain ⟨offD,⟨⟨offEar,offW⟩,offJ⟩,offCut⟩ := free
  exact ⟨P,hp,gl.best P hp,Finset.disjoint_union_right.mpr ⟨offD,offEar⟩,offW,offJ,offCut⟩

lemma untouched_sub (d : Donor C) (P : Finset V) : untouched d P ⊆ d.W := filter_subset _ _

lemma Avoids.away {d : Donor C} (hp : Avoids d P) (sub : U ⊆ untouched d P) :
    Disjoint P (d.Z U) := by
  refine Finset.disjoint_union_right.mpr ⟨hp.clear,Finset.disjoint_left.mpr ?_⟩
  intro v hv h
  obtain ⟨y,hy,mem⟩ := mem_biUnion.mp h
  exact Finset.disjoint_left.mp (mem_filter.mp (sub hy)).2 hv mem

/-- Restrict only the list of labels eligible for the sample. The
receiving table and its higher-degree rows are unchanged. -/
def Avoids.cover {d : Donor C} (hp : Avoids d P)
    (pr : C.Pruned m (classLoss k)) (conn : ConnectedOn G D)
    (block : BlockOff G J P) (dj : D ⊆ J)
    (long : 100*(0+1) ≤ circumference G J) (sub : U ⊆ untouched d P) :
    (d.receivers pr).Cover (untouched d P) U (d.Z U) P J 0 :=
  { d.cover pr conn (sub.trans (untouched_sub d P)) hp.best block dj long hp.terminals
      (hp.away sub) with
    sample := sub
    safe := hp.terminals.mono_right (untouched_sub d P) }

lemma cube_order (gl : Global G F D X ξ k) :
    Rate.UB k (Fintype.card V) (2 + (1-ξ)) := by
  rw [show (2:ℝ) + (1-ξ) = 3-ξ by ring]
  exact gl.order

/-- The circumference bounds use the marks on the original cycle.
The same inequalities hold before choosing any sublist of the donor. -/
theorem donor_block (large : Rate.Large ξ k) (gl : Global G F D X ξ k)
    (mem : P ∈ F) (miss : Disjoint P D) :
    ∃ J, BlockOff G J P ∧ D ⊆ J ∧ 100*(0+1) ≤ circumference G J ∧
      k ≤ 10^7 * circumference G J ∧ k * circumference G J ≤ 10^7 * Fintype.card V := by
  obtain ⟨y,c,cy,eq⟩ := gl.cycle
  have two : TwoOn G D := by rw [← eq]; exact TwoOn.of_cycle cy
  obtain ⟨J,sub,off⟩ := two.max_off miss
  have marks : k/5000 ≤ D.card :=
    gl.marked D (fun x _ hx _ p => ⟨x,hx,p.start_mem_support⟩)
  have min : D.card ≤ circumference G J := by
    rw [← eq,cycle_card cy]
    exact le_circumference cy (eq.le.trans sub)
  have big := large.block_base
  have enough : k ≤ 6000*(k/5000) := by omega
  have strict : 10^9 * Fintype.card V < k^3 := by
    apply ((large.constant (10^9) (by decide)).mul (cube_order gl) large).lt
      (large.own.2.power 3) large
    norm_num
    unfold sl η
    linarith only [large.pos]
  have upper : k * circumference G J ≤ 4*Fintype.card V := by
    have cap := off.circumference_bound mem gl.marked gl.intersect
      (by rw [gl.tau]; exact gl.minimum) gl.best
      (ℓ:=Fintype.card V) (fun U _ => (card_le_univ U).trans (Nat.le_succ _))
      (by rw [gl.tau]; exact enough) (by rw [gl.tau]; exact strict) sub (Nat.zero_le _)
    rwa [gl.tau] at cap
  exact ⟨J,off,sub,by omega,by omega,by omega⟩

theorem donor_table (large : Rate.Large ξ k) (lev : Level ξ k m s R)
    (pr : C.Pruned m (classLoss k))
    (row : Rate.LB k ((s/10+16*classLoss k-1)/(16*classLoss k)) (1-gain ξ))
    (degree : Rate.LB k ((C.degree+15)/16) (1-7*gain ξ))
    (d : Donor C) (stock : Rate.LB k (untouched d P).card (1-gain ξ)) :
    CubeGain.TableSize ξ k (untouched d P).card (Table.rows (d.receivers pr).E).card
      C.gates.card ((s/10+16*classLoss k-1)/(16*classLoss k)) ((C.degree+15)/16) := by
  have labels := donor_labels_small large lev d
  have cnt : (untouched d P).card ≤ d.W.card := card_le_card (untouched_sub d P)
  have rows : (Table.rows (d.receivers pr).E).card ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have columns : C.gates.card ≤ R.pool.card := card_le_card C.sub
  have exponent : (1:ℝ)+(1-ξ)+η ξ = 2-ξ+η ξ := by ring
  exact ⟨stock,by omega,
    (show Rate.UB k m (1+(1-ξ)+η ξ) from by rw [exponent]; exact lev.mhi).shrink rows,
    (show Rate.UB k R.pool.card (1+(1-ξ)+η ξ) from by rw [exponent]; exact lev.terminals).shrink columns,
    row,degree⟩

/-- Almost every eligible spoke must meet this donor's avoided member. -/
theorem untouched_lt (large : Rate.Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (pr : C.Pruned m (classLoss k))
    (close : CubeGain.Closing ξ k)
    (row : Rate.LB k ((s/10+16*classLoss k-1)/(16*classLoss k)) (1-gain ξ))
    (degree : Rate.LB k ((C.degree+15)/16) (1-7*gain ξ))
    (d : Donor C) (mem : P ∈ F) (hp : Avoids d P) :
    ((untouched d P).card : ℝ) < (k:ℝ)^(1-gain ξ) := by
  by_contra! stock
  obtain ⟨J,block,dj,long,low,hi⟩ := donor_block large gl mem
    (hp.clear.mono_right subset_union_left)
  obtain ⟨x,cycle,cy,base⟩ := gl.cycle
  have conn : ConnectedOn G D := base ▸ walk_connectedOn cycle
  exact close (d.receivers pr) d.ear d.Z
    (fun _ h => hp.cover pr conn block dj long h)
    (fun U _ => d.H_sub_Z U)
    (fun _ h => d.attached (h.trans (untouched_sub d P)))
    (d.many_subset pr (untouched_sub d P)) cycle base dj cy
    (cube_order gl) low hi (donor_table large lev pr row degree d stock)

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Recovering the number of labels available for redirection

The dense row estimate has enough slack to keep the rounded lower
bound even after deleting all untouched labels. The logarithmic
factors are uniform over the donor and the level.
-/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Search Rate Filter
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s k : ℕ} {ξ : ℝ}
    {R : Field G F D m s (logK k)} {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

theorem avoid_row (large : Rate.Large ξ k) (lev : Level ξ k m s R) :
    Rate.LB k ((s/10+16*classLoss k-1)/(16*classLoss k)) (1-gain ξ) :=
  (ClassCounts.rounded_rows large (s:=s) lev.supply).mono large (by
    unfold gain η
    linarith only [large.pos])

/-- We use a floor in the stock estimate. This avoids any loss in
deducting untouched labels from the chosen donor. -/
theorem donor_floor (large : Rate.Large ξ k) (lev : Level ξ k m s R) :
    Rate.LB k ((s/10)/(16*classLoss k)) (1-η ξ/12) := by
  have upper : UB k (16*classLoss k) (3*sl ξ) := by
    have h := (large.constant 1024 (by decide)).mul (large.log_le.power 2) large
    rw [show 16 * classLoss k = 1024 * (logK k)^2 by unfold classLoss; ring]
    apply h.mono large
    norm_num
    linarith
  have supply : LB k s (1-η ξ/1000) := lev.supply
  have tenth : LB k (s/10) (1 - 3*sl ξ) := by
    apply supply.remove large (large.constant 10 (by decide)) (by decide)
    · unfold sl
      linarith only [large.ηpos]
    · unfold sl η
      linarith only [large.small]
  have loss : 0 < 16*classLoss k := by unfold classLoss logK; positivity
  apply tenth.remove large upper loss
  · unfold sl
    linarith only [large.ηpos]
  · unfold η
    linarith only [large.small]

theorem donor_stock (pr : C.Pruned m (classLoss k)) (d : Donor C) :
    2*((s/10)/(16*classLoss k)) ≤ d.W.card := by
  have loss : 0 < classLoss k := by unfold classLoss logK; positivity
  have dense := pr.dense d.i d.row_mem
  have pay : s/10 ≤ 8*classLoss k*d.W.card := by
    apply dense.trans
    exact (Nat.mul_le_mul_left _ d.many).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*classLoss k by omega)
  rw [← Nat.mul_assoc,show 8*classLoss k*2 = 16*classLoss k by ring]
  exact (Nat.mul_div_le _ _).trans pay

theorem touched_lb (large : Rate.Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (pr : C.Pruned m (classLoss k))
    (close : CubeGain.Closing ξ k)
    (degree : Rate.LB k ((C.degree+15)/16) (1-7*gain ξ))
    (d : Donor C) (mem : P ∈ F) (hp : Avoids d P) :
    Rate.LB k (touched d P).card (1-η ξ/12) := by
  have stock := donor_floor large lev
  have low := untouched_lt large gl lev pr close (avoid_row large lev) degree d mem hp
  have comp := stock.mono large (y:=1-gain ξ) (by
    unfold gain η
    linarith only [large.pos])
  have few : (untouched d P).card < (s/10)/(16*classLoss k) := by
    exact_mod_cast low.trans_le comp.val
  apply stock.enlarge
  rw [touched,card_sdiff_of_subset (untouched_sub d P)]
  have := donor_stock pr d
  omega

theorem many_touched (large : Rate.Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (pr : C.Pruned m (classLoss k))
    (close : CubeGain.Closing ξ k)
    (degree : Rate.LB k ((C.degree+15)/16) (1-7*gain ξ)) (d : Donor C) :
    ∃ P ∈ F, Avoids d P ∧ Rate.LB k (touched d P).card (1-η ξ/12) := by
  obtain ⟨P,mem,avoid⟩ := choose_avoid large gl lev d
  exact ⟨P,mem,avoid,touched_lb large gl lev pr close degree d mem avoid⟩

/-- The threshold can be fixed before the graph and its donor are chosen. -/
theorem eventually_many_touched (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
      {F : Set (Finset V)} {D X : Finset V} {m s : ℕ}
      {R : Field G F D m s (logK k)} {A : LineFamily R (s/10) (width ξ k)} {C : Class A},
      Global G F D X ξ k → Level ξ k m s R → C.Pruned m (classLoss k) →
      Rate.LB k ((C.degree+15)/16) (1-7*gain ξ) → ∀ d : Donor C,
      ∃ P ∈ F, Avoids d P ∧ Rate.LB k (touched d P).card (1-η ξ/12) := by
  filter_upwards [Rate.eventually_large pos small,CubeGain.eventually_closing pos small]
    with k large close
  intro V _ _ G F D X m s R A C gl lev pr degree d
  exact many_touched large gl lev pr close degree d

end LargeTransversals.Upper.Cube

end

end
