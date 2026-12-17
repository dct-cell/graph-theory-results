module

public import LPTLCT.Upper.Parallel.TargetsPart1

@[expose] public section

section

noncomputable section

/-!
# Binary crossing counts and exterior meetings

The exceptional labels are removed from the physical table before
choosing a representative for any panel. The resulting bisection
estimate holds for every subtable of the survivors.
-/

namespace LargeTransversals.Upper.Poly.Contacts
open Finset Search.Split Cube.Bisect Cube.Terminal

variable {k j d h s r b : ℕ} {E Q : Table} {target : ℕ → ℕ}
    {A : Panel j} {P : Atlas k j} {Y : Finset ℕ}

theorem crossings (ord : Monotone target) (direct : Direct (atPanel A E) A.group target)
    (no : NoMatch A (Cross E target d) r) :
    Controlled A (Cross E target d) r := by
  refine ⟨?_,no⟩
  intro node i l hi hl g ai
  obtain ⟨x,y,ix,iy,txy,_,xs,ys,bx,by'⟩ := hi.positions
  obtain ⟨u,v,lu,lv,tuv,_,us,vs,bu,bv⟩ := hl.positions
  have xv := before_of_bits (xs.trans vs.symm) bx bv
  have uy := before_of_bits (us.trans ys.symm) bu by'
  have eq : target x = target u :=
    le_antisymm ((ord xv.le).trans_eq tuv.symm) ((ord uy.le).trans_eq txy.symm)
  have al : A.Active (A.group l) := g ▸ ai
  by_contra ne
  exact direct i l ne g x v u y xv uy (eq.trans tuv) eq txy
    (mem_atPanel.mpr ⟨ix,ai⟩) (mem_atPanel.mpr ⟨lv,al⟩)
    (mem_atPanel.mpr ⟨lu,al⟩) (mem_atPanel.mpr ⟨iy,ai⟩)

theorem pairs (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sub : labels E ⊆ Y) (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (pos : 0 < r) (ctrl : ∀ w d, d < h → Controlled (P w) (Cross E target d) r) :
    ∃ del ⊆ labels E, del.card ≤ 2*r*s^2*h ∧
      ∀ Q ⊆ remain E del, Q.card ≤
        (Q.image (fun p => (p.1,target p.2))).card + h*((points Q).card + r*s^3) := by
  let sites (d : ℕ) := (points E).image (sector d)
  have each := fun d (hd : d < h) => prune (restrict pl sub)
    ((size_mono P sub).trans size) (sites d) pos (fun w => ctrl w d hd)
  choose! del inside plan using each
  let D := (range h).biUnion del
  have inc : D ⊆ labels E := by
    intro i hi
    obtain ⟨d,hd,mem⟩ := mem_biUnion.mp hi
    exact inside d (mem_range.mp hd) mem
  have bound : D.card ≤ 2*r*s^2*h := by
    have rate := card_biUnion_le_card_mul (range h) del (2*r*s^2)
      (fun d hd => (plan d (mem_range.mp hd)).1)
    rw [card_range,Nat.mul_comm] at rate
    exact rate
  refine ⟨D,inc,bound,?_⟩
  intro F subF
  have full : F ⊆ E := subF.trans (remain_sub _ _)
  apply charge_le ord (fun e he => small e (full he))
  intro d hd M test
  have take : ∀ p ∈ M.image (division d), p.1 ∈ labels E ∧ p.1 ∉ del d ∧ p.2 ∈ sites d ∧
      Cross E target d p.2 p.1 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨q,b⟩ := test e he
    have mem := full b.west
    change e.1 ∈ labels E ∧ e.1 ∉ del d ∧ sector d e.2 ∈ sites d ∧ Cross E target d (sector d e.2) e.1
    exact ⟨mem_image_of_mem _ mem,fun miss => (mem_filter.mp (subF b.west)).2
      (mem_biUnion.mpr ⟨d,mem_range.mpr hd,miss⟩),
      mem_image_of_mem _ (mem_image_of_mem _ mem),(split_cross b).mono full⟩
  have images : (M.image (division d)).image Prod.snd ⊆ (points F).image (sector d) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨_,b⟩ := test e he
    exact mem_image_of_mem _ (mem_image_of_mem _ b.west)
  exact ((plan d hd).2 _ take).trans
    (Nat.add_le_add_right ((card_le_card images).trans card_image_le) _)

variable {α : Type*} [DecidableEq α] {O : Finset (ℕ × α)}

theorem exterior (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sub : O.image Prod.fst ⊆ Y)
    (ctrl : ∀ w, Controlled (P w) (fun x i => (i,x) ∈ O) 3) :
    ∃ del ⊆ O.image Prod.fst, del.card ≤ 6*s^2 ∧
      (O.filter fun e => e.1 ∉ del).card ≤ (O.image Prod.snd).card + 3*s^3 := by
  obtain ⟨D,inc,le,bound⟩ := prune (restrict pl sub) ((size_mono P sub).trans size)
    (O.image Prod.snd) (by decide : 0 < 3) ctrl
  refine ⟨D,inc,le,?_⟩
  let M := O.filter fun e => e.1 ∉ D
  have test : ∀ e ∈ M, e.1 ∈ O.image Prod.fst ∧ e.1 ∉ D ∧
      e.2 ∈ O.image Prod.snd ∧ (e.1,e.2) ∈ O := by
    intro e he
    obtain ⟨mem,miss⟩ := mem_filter.mp he
    exact ⟨mem_image_of_mem _ mem,miss,mem_image_of_mem _ mem,mem⟩
  exact (bound M test).trans
    (Nat.add_le_add_right (card_le_card (image_mono _ (filter_subset _ _))) _)

end LargeTransversals.Upper.Poly.Contacts

end

end

section

noncomputable section

/-!
# Summing the representative estimates of the active groups

The physical table of survivors is common. A panel contributes each
of its active group-terminal pairs once, using a representative chosen
after the deletion. The first-arrival bound is applied only after keeping
one representative of each label-target pair in the same group.
-/

namespace LargeTransversals.Upper.Poly.Contacts

open Finset Cube.Terminal

variable {k j b h s B : ℕ} {Y : Finset ℕ} {E F : Table} {target : ℕ → ℕ}
    {P : Atlas k j} {A : Panel j}

theorem single_panel (sub : labels E ⊆ Y)
    (first : FirstBound (atPanel A E) A.group target b)
    (le : ∀ Q ⊆ E, Q.card ≤ (Q.image (fun e => (e.1,target e.2))).card + B) :
    (cells (atPanel A E) A.group).card ≤ b*(Y.image A.group).card + B := by
  obtain ⟨Q,reps⟩ := choose_reps (atPanel A E) A.group
  have hit : ∀ e ∈ atPanel A E, A.group e.1 ∈ Y.image A.group :=
    fun _ he => mem_image_of_mem _ (sub (mem_image_of_mem _ (atPanel_sub _ _ he)))
  rw [← reps.card]
  exact (le Q (reps.sub.trans (atPanel_sub _ _))).trans
    (Nat.add_le_add_right (reps.pairs (Y.image A.group) hit first) _)

theorem sum_panels (size : Atlas.size P Y ≤ s) (sub : labels E ⊆ Y)
    (first : ∀ w, FirstBound (atPanel (P w) E) (P w).group target b)
    (le : ∀ Q ⊆ E, Q.card ≤ (Q.image (fun e => (e.1,target e.2))).card + B) :
    total P E ≤ b*s + panels k*B := by
  have sum := sum_le_sum (s := univ)
    (fun w _ => single_panel sub (first w) le)
  unfold total
  refine sum.trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const_nat (f := fun _ : Index k => B) (fun _ _ => rfl),
    card_univ, Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left b size) _

/-- The deletion independent of the representatives, its exact size
and the resulting joint group-terminal count. -/
theorem raw (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sub : labels E ⊆ Y) (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (tests : ∀ w, Land.Tests (P w) E target b) :
    ∃ del ⊆ labels E, del.card ≤ 24*s^2*h ∧
      total P (remain E del) ≤ b*s + panels k*(h*((points E).card + 12*s^3)) := by
  obtain ⟨del,inc,num,count⟩ := pairs pl size sub small ord (by decide : 0 < 12)
    (fun w d _ => crossings ord (tests w).direct ((tests w).matching d))
  have lt := remain_sub E del
  refine ⟨del,inc,num,sum_panels size ((labels_mono lt).trans sub)
    (fun w => ((tests w).mono lt).first) ?_⟩
  intro Q q
  exact (count Q q).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left h (Nat.add_le_add_right
      (card_le_card (image_mono Prod.snd (q.trans lt))) _)) _)

end LargeTransversals.Upper.Poly.Contacts

end

end

section

noncomputable section

/-!
# Paying for the panel index

The total number of groups is charged only once in the first-arrival
term. The second term pays for the binary depths separately in every
panel. Both terms fit within the same power bound, uniformly in the
current population of rows.
-/

namespace LargeTransversals.Upper.Poly.Contacts
open Finset Search Cube Real

variable {ξ : ℝ} {k m s h u b : ℕ}

theorem panels_le (num : Number.Scale ξ k) :
    (panels k:ℝ) ≤ (k:ℝ)^(40*η ξ) := by
  calc
    _ = (logK k:ℝ)^40 := by rw [panels_eq,Nat.cast_pow]
    _ ≤ ((k:ℝ)^(η ξ))^40 := pow_le_pow_left₀ (Nat.cast_nonneg _) num.log_le _
    _ = _ := by
      rw [← rpow_mul_natCast num.kpos.le]
      congr 1
      push_cast
      ring

theorem sum_le (num : Number.Scale ξ k) (l : Number.Layer ξ k m s)
    (height : h ≤ 3*logK k) (first : (b:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ))
    (sites : (u:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    ((b*s + panels k*(h*(u+12*s^3)):ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/12) := by
  have cube : ((12*s^3 : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
    rw [Nat.mul_comm]
    exact num.cross_scaled l (by have := num.loglo; omega)
  have cells : ((u+12*s^3:ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/10+η ξ) := by
    rw [Nat.cast_add]
    exact num.terminal_large.pair sites cube le_rfl (by linarith only [num.pos])
  have mult : ((panels k*h:ℕ):ℝ) ≤ (k:ℝ)^(42*η ξ) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (panels_le num) (num.log_charge (show h ≤ 100*logK k by omega))
      (Nat.cast_nonneg h) (by positivity)).trans_eq ?_
    rw [← rpow_add num.kpos]
    congr 1
    ring
  have priced : ((panels k*(h*(u+12*s^3)):ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/10+43*η ξ) := by
    rw [← Nat.mul_assoc,Nat.cast_mul]
    refine (mul_le_mul mult cells (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_left_comm,← rpow_add num.kpos]
    congr 2
    ring
  rw [Nat.cast_add]
  exact num.terminal_large.pair (num.tags l first) priced
    (by unfold η; linarith only [num.pos]) (by unfold η; linarith only [num.pos])

theorem delete_le (num : Number.Scale ξ k) (l : Number.Layer ξ k m s)
    (height : h ≤ 3*logK k) : ((24*s^2*h:ℕ):ℝ) ≤ m*(k:ℝ)^(-ξ/2) := by
  have first : ((0:ℕ):ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ) := by simp; positivity
  have sites : ((0:ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/10) := by simp; positivity
  exact (num.bill l height first sites).rows

theorem exterior_le (num : Number.Scale ξ k) (l : Number.Layer ξ k m s)
    (sites : (u:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    ((u+3*s^3:ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/12) := by
  have cross : ((3*s^3 : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
    rw [Nat.mul_comm]
    exact num.cross_scaled l (by have := num.loglo; omega)
  rw [Nat.cast_add]
  exact num.terminal_large.pair sites cross
    (by unfold η; linarith only [num.pos]) (by unfold η; linarith only [num.pos])

end LargeTransversals.Upper.Poly.Contacts

end

end

section

noncomputable section

/-!
# Selecting the surviving rows before parallel batching

Both input tables use the original physical labels. No charges or
deletions depend on how the later batches are formed.
-/

namespace LargeTransversals.Upper.Poly.Contacts
open Finset Search Cube.Terminal

variable {α : Type*} [DecidableEq α] {k j m s b : ℕ} {ξ : ℝ}
  {P : Atlas k j} {Y : Finset ℕ} {E : Table} {target : ℕ → ℕ}
  {O : Finset (ℕ × α)}

/-- All active group-terminal pairs in all panels combined. -/
theorem track (num : Cube.Number.Scale ξ k) (l : Cube.Number.Layer ξ k m s)
    (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sub : labels E ⊆ Y) (small : ∀ e ∈ E, e.2 < 2^(3*logK k))
    (ord : Monotone target) (tests : ∀ w, Land.Tests (P w) E target b)
    (first : (b:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ))
    (sites : ((points E).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    ∃ del ⊆ labels E, del.card ≤ 24*s^2*(3*logK k) ∧
      (del.card:ℝ) ≤ m*(k:ℝ)^(-ξ/2) ∧
      (total P (remain E del):ℝ) ≤ m*(k:ℝ)^(1-ξ/12) := by
  obtain ⟨del,inside,smallD,count⟩ := raw pl size sub small ord tests
  exact ⟨del,inside,smallD,(Nat.cast_le.mpr smallD).trans (delete_le num l le_rfl),
    (Nat.cast_le.mpr count).trans (sum_le num l le_rfl first sites)⟩

/-- Exterior meetings use the same panel argument at just one depth. -/
theorem outside (num : Cube.Number.Scale ξ k) (l : Cube.Number.Layer ξ k m s)
    (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sub : O.image Prod.fst ⊆ Y)
    (ctrl : ∀ w, Controlled (P w) (fun x i => (i,x) ∈ O) 3)
    (sites : ((O.image Prod.snd).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    ∃ ext : Cube.Terminal.Exterior O ξ k m, ext.del.card ≤ 6*s^2 := by
  obtain ⟨del,inside,smallD,count⟩ := exterior pl size sub ctrl
  have t : del.card ≤ 24*s^2*1 := by
    rw [Nat.mul_one]
    exact smallD.trans (Nat.mul_le_mul_right _ (by decide))
  have bound := (Nat.cast_le.mpr t).trans
    (delete_le num l (show 1 ≤ 3*logK k by have := num.loglo; omega))
  exact ⟨⟨del,inside,bound,(Nat.cast_le.mpr count).trans (exterior_le num l sites)⟩,smallD⟩

end LargeTransversals.Upper.Poly.Contacts

end

end
