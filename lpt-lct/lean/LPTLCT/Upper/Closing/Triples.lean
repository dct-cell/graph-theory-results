module

public import LPTLCT.Upper.Physical.Collect

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {r Δ B h n : ℕ}

namespace Grid

/-- If every remaining tile has lost half its marks, the total loss
charged to used tiles and used labels bounds every incidence. -/
lemma exhausted (Q : Grid I V W U r Δ B)
    (X : Finset I) (Y : Finset V) (sub : Y ⊆ W)
    (lost : ∀ i ∈ Q.tiles, i ∉ X → 2 * (Q.marks i \ Y).card ≤ (Q.marks i).card) :
    (∑ i ∈ Q.tiles, (Q.marks i).card) ≤ X.card * r + 2 * (Y.card * (32 * Δ)) := by
  have each (i : I) (hi : i ∈ Q.tiles) :
      (Q.marks i).card ≤ (if i ∈ X then r else 0) + 2 * (Q.marks i ∩ Y).card := by
    by_cases done : i ∈ X
    · rw [ite_eq_left done]
      exact (Q.bound i hi).trans (Nat.le_add_right _ _)
    rw [ite_eq_right done]
    have l := lost i hi done
    have eq := card_sdiff_add_card_inter (Q.marks i) Y
    omega
  have bound : (∑ i ∈ Q.tiles, if i ∈ X then r else 0) ≤ X.card * r := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2))
  have cost : (∑ i ∈ Q.tiles, (Q.marks i ∩ Y).card) ≤ Y.card * (32 * Δ) := by
    rw [incidence_flip]
    simpa only [smul_eq_mul] using sum_le_card_nsmul Y
      (fun y => #{i ∈ Q.tiles | y ∈ Q.marks i}) (32*Δ) (fun y hy => Q.degree y (sub hy))
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add bound (Nat.mul_le_mul_left _ cost)

/-- Even after the previous choices have been fixed, an unused tile
retains more than half its marks, hence more than one sixth of r. -/
theorem fresh_middle (Q : Grid I V W U r Δ B)
    (hr : 0 < r) (mass : r ≤ Δ) (room : 10000*(n+1) ≤ W.card)
    (X : Finset I) (Y : Finset V) (sub : Y ⊆ W)
    (few : X.card ≤ n) (less : Y.card ≤ n*3) :
    ∃ i ∈ Q.tiles, i ∉ X ∧ r < 6*(Q.marks i \ Y).card := by
  by_contra! h
  have all := Q.exhausted X Y sub (fun i hi a => by
    have := h i hi a
    have := Q.large i hi
    omega)
  have total := Q.density.trans (Nat.mul_le_mul_left _ all)
  have row := Nat.mul_le_mul few mass
  have col := Nat.mul_le_mul_right (32*Δ) less
  have lower := Nat.mul_le_mul_right Δ room
  rw [show n * 3 * (32 * Δ) = 96 * (n * Δ) by ring] at col
  rw [mul_assoc,add_mul,one_mul] at lower
  omega

end Grid

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {r Δ B h n : ℕ}

/-! ## Spaced marks on a single row interval -/

omit [DecidableEq V] in
private lemma cost_near (S : Finset V) (p : V → ℕ)
    (inj : Set.InjOn p ↑S) (z : V) (g : ℕ) :
    #{y ∈ S | Nat.dist (p y) (p z) < g} ≤ 2*g := by
  rw [← card_range (2*g)]
  refine card_le_card_of_injOn (fun y => p y + g - p z) ?_ ?_
  · intro y hy
    have inside := (mem_filter.mp hy).2
    rw [Nat.dist] at inside
    apply mem_range.mpr
    change p y + g - p z < 2*g
    omega
  intro y hy w hw eq
  obtain ⟨mem,near⟩ := mem_filter.mp hy
  obtain ⟨mem',near'⟩ := mem_filter.mp hw
  apply inj mem mem'
  rw [Nat.dist] at near near'
  dsimp only at eq
  omega

/-- Each choice excludes at most twice the separation parameter. -/
lemma spread_marks (S : Finset V) (p : V → ℕ)
    (inj : Set.InjOn p ↑S) {g : ℕ} (pos : 0 < g)
    (n : ℕ) (room : n * (2*g) ≤ S.card) :
    ∃ f : Fin n → V, (∀ i, f i ∈ S) ∧
      ∀ i j, i ≠ j → g ≤ Nat.dist (p (f i)) (p (f j)) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨f,mem,far⟩ := ih (by omega)
    let bad (i : Fin n) := S.filter fun y => Nat.dist (p y) (p (f i)) < g
    have small : (univ.biUnion bad).card ≤ n*(2*g) := by
      refine card_biUnion_le.trans ?_
      simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
        sum_le_card_nsmul univ (fun i => (bad i).card) (2*g)
          (fun i _ => cost_near S p inj (f i) g)
    obtain ⟨y,hy,fresh⟩ := exists_mem_notMem_of_card_lt_card
      (show (univ.biUnion bad).card < S.card by omega)
    have sep (i : Fin n) : g ≤ Nat.dist (p y) (p (f i)) := by
      by_contra! close
      exact fresh (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hy,close⟩⟩)
    refine ⟨Fin.cons y f,?_,?_⟩
    · intro i
      induction i using Fin.cases
      · simpa only [Fin.cons_zero] using hy
      · simpa only [Fin.cons_succ] using mem _
    intro i j ne
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => simpa only [Fin.cons_zero,Fin.cons_succ] using sep j
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,Fin.cons_succ,Nat.dist_comm]
        exact sep i
      | succ j =>
        simpa only [Fin.cons_succ] using far i j (fun h => ne (congrArg Fin.succ h))

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {r Δ B h n : ℕ}

namespace Grid

/-- A collection of distinct tiles, with three widely spaced marks
per tile. No two of the selected marks use the same label anywhere. -/
theorem triples (Q : Grid I V W U r Δ B) (hr : 10000 ≤ r) (mass : r ≤ Δ)
    (room : 10000*h ≤ W.card) :
    ∃ tile : Fin h → I, ∃ gate : Fin h → Fin 3 → V,
      Function.Injective tile ∧ (∀ i, tile i ∈ Q.tiles) ∧
      Function.Injective (fun z : Fin h × Fin 3 => gate z.1 z.2) ∧
      (∀ i a, gate i a ∈ Q.marks (tile i)) ∧
      (∀ i a b, a ≠ b → r/100 ≤
        Nat.dist (Q.pos (tile i) (gate i a)) (Q.pos (tile i) (gate i b))) := by
  induction h with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun z => Fin.elim0 z.1,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨t,g,ti,tm,gi,gm,old⟩ := ih (by omega)
    let X := univ.image t
    let Y := univ.image (fun z : Fin h × Fin 3 => g z.1 z.2)
    have sub : Y ⊆ W := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact Q.hsub _ (tm z.1) (gm z.1 z.2)
    have few : X.card ≤ h := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    have less : Y.card ≤ h*3 := card_image_le.trans
      (by rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
    obtain ⟨i,hi,new,big⟩ := Q.fresh_middle (by omega) mass room X Y sub few less
    let S := Q.marks i \ Y
    have inj : Set.InjOn (Q.pos i) ↑S := by
      intro a ha b hb
      exact Q.inj i hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    obtain ⟨f,sel,far⟩ := spread_marks S (Q.pos i) inj (g := r/100)
      (by omega) 3 (by unfold S; omega)
    have fresh (a : Fin 3) (j : Fin h) (b : Fin 3) : f a ≠ g j b :=
      fun eq => (mem_sdiff.mp (sel a)).2 (mem_image.mpr ⟨(j,b),mem_univ _,eq.symm⟩)
    have distinct : Function.Injective f := by
      intro a b eq
      by_contra ne
      have d := far a b ne
      rw [eq,Nat.dist_self] at d
      omega
    refine ⟨Fin.cons i t,Fin.cons f g,Fin.cons_injective_of_injective ?_ ti,?_,?_,?_,?_⟩
    · rintro ⟨j,eq⟩
      exact new (mem_image.mpr ⟨j,mem_univ _,eq⟩)
    · intro j
      induction j using Fin.cases
      · simpa only [Fin.cons_zero] using hi
      · simpa only [Fin.cons_succ] using tm _
    · rintro ⟨j,a⟩ ⟨l,b⟩ eq
      induction j using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero] at eq
          exact Prod.ext rfl (distinct eq)
        | succ l =>
          simp only [Fin.cons_zero,Fin.cons_succ] at eq
          exact (fresh a l b eq).elim
      | succ j =>
        induction l using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero,Fin.cons_succ] at eq
          exact (fresh b j a eq.symm).elim
        | succ l =>
          simp only [Fin.cons_succ] at eq
          have e : (j,a) = (l,b) := gi eq
          exact Prod.ext (congrArg Fin.succ (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · intro j a
      induction j using Fin.cases
      · simpa only [Fin.cons_zero] using (mem_sdiff.mp (sel a)).1
      · simpa only [Fin.cons_succ] using gm _ a
    intro j a b ne
    induction j using Fin.cases
    · simpa only [Fin.cons_zero] using far a b ne
    · simpa only [Fin.cons_succ] using old _ a b ne

end Grid

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

/-! ## Three-contact supports on clean row intervals

All attachments are already protected. Every contiguous interval
therefore has every one of its marks available during the geometric
cleaning step. The subsequent choice uses one tile per triple.
-/

variable (X : Receivers C H r0 Δ) {r ht : ℕ}

theorem all_rate (W : Finset V) (r : ℕ) : X.PanelRate W W r 1 := by
  intro i l hl _
  have sub : l.toFinset ⊆ W := by
    intro y hy
    have mark : y ∈ (X.ordered W i).toFinset :=
      List.mem_toFinset.mpr (hl.sublist.subset (List.mem_toFinset.mp hy))
    rw [X.ordered_set] at mark
    exact (X.mem_marks.mp mark).1
  rw [inter_eq_right.mpr sub,List.toFinset_card_of_nodup
    ((X.ordered_nodup W i).sublist hl.sublist),one_mul]
  exact div_le_self (Nat.cast_nonneg _) (by norm_num)

/-- With every terminal protected, the large-row condition supplies a
linear number of disjoint triples. Each pair of gates in a triple can
be joined in the same private tile, losing no index to an intermediate
chain construction. -/
theorem long_cables (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (hr : 10000 ≤ r) (mass : r ≤ Δ) (room : 10000*ht ≤ W.card)
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ) :
    ∃ gate : Fin ht → Fin 3 → V,
      Function.Injective (fun z : Fin ht × Fin 3 => gate z.1 z.2) ∧
      (∀ i a, gate i a ∈ W) ∧ Nonempty (Cables G Z P gate (r/100)) := by
  have enough : 100 ≤ (1:ℝ)*r := by
    rw [one_mul]
    exact_mod_cast (show 100 ≤ r by omega)
  obtain ⟨Q,clean⟩ := X.clean_grid cov many (by omega : 1000 ≤ r) enough
    (X.all_rate W r) heavy small
  obtain ⟨tile,gate,ti,tm,gi,gm,apart⟩ := Q.triples hr mass room
  let Y := clean.geometry cov
  refine ⟨gate,gi,fun i a => Q.hsub _ (tm i) (gm i a),
    ⟨⟨fun i => Y.body (tile i),?_,?_,?_,?_⟩⟩⟩
  · exact fun i j ne => Y.apart _ (tm i) _ (tm j) (ti.ne ne)
  · exact fun i => Y.free _ (tm i)
  · exact fun i => Y.safe _ (tm i)
  intro i a b ne
  have diff : gate i a ≠ gate i b := fun h => ne (congrArg Prod.snd
    (gi (a₁ := (i,a)) (a₂ := (i,b)) h))
  obtain ⟨p,hp,len,inside⟩ := Y.walk _ (tm i) _ (gm i a) _ (gm i b) diff
  exact ⟨p,hp,(apart i a b ne).trans ((le_max_left _ _).trans len),inside⟩

end Receivers
end LargeTransversals.Upper.Physical

end

end
