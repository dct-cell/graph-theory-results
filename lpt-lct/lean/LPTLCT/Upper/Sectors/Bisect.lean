module

public import LPTLCT.Upper.Sectors.Sizes
public import LPTLCT.Upper.Sectors.Fresh
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

section

noncomputable section

/-!
# The actual simultaneous payments

All discarded bases are removed before paying for incidences. The
remaining set still contains at least half the original labels. Pay for
surviving terminal contacts, not for every contact of a discarded row.
-/

namespace LargeTransversals.Upper.Cube.Bisect

open Finset Search SimpleGraph Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
    {ξ : ℝ} {k m d s b : ℕ}

/-- Remaining physical labels, after both terminal filters. -/
def candidates (r : Fresh.Run q front) (W : Terminal.Selection r.E (Fresh.target q) ξ k m)
    (O : Terminal.Exterior r.O ξ k m) := Fresh.labels q \ W.drop O

section

variable (r : Fresh.Run q front) (W : Terminal.Selection r.E (Fresh.target q) ξ k m)
    (O : Terminal.Exterior r.O ξ k m)

theorem candidates_sub : candidates r W O ⊆ Fresh.labels q := sdiff_subset

theorem outside_sub :
    (r.O.filter fun e => e.1 ∈ candidates r W O) ⊆ Terminal.surviving r.O O.del := by
  intro e he
  obtain ⟨hit,mem⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hit,fun h => (mem_sdiff.mp mem).2 (mem_union_right _ h)⟩

theorem inside_sub :
    ((Terminal.missed r.E W.W).filter fun e => e.1 ∈ candidates r W O) ⊆
      Terminal.missed (Terminal.remain r.E W.del) W.W := by
  intro e he
  obtain ⟨hit,mem⟩ := mem_filter.mp he
  obtain ⟨a,b⟩ := mem_filter.mp hit
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,fun h =>
    (mem_sdiff.mp mem).2 (mem_union_left _ h)⟩,b⟩

end

/-- Converting a hundredth of a full population to one sixth of
any subset of size at least one half. -/
theorem sixth {a b c m : ℕ} (small : 100*a ≤ b*m) (half : m ≤ 2*c) :
    6*a ≤ b*c := by
  have key := small.trans (Nat.mul_le_mul_left b half)
  rw [show b*(2*c) = 2*(b*c) by ring] at key
  omega

/-- Reserve one additional cut point per row, for its own base. -/
theorem sixth_cost {a b c m : ℕ} (small : 1000*a ≤ m*b) (half : m ≤ 2*c) :
    6*a ≤ (b/10-1+1)*c := by
  have div : b ≤ 20*(b/10-1+1) := by omega
  have key := small.trans (Nat.mul_le_mul half div)
  rw [show 2*c*(20*(b/10-1+1)) = 40*((b/10-1+1)*c) by ring] at key
  omega

namespace Budget

variable (u : Budget q front ξ k m d s)
include u

theorem ten : 10 ≤ m := by
  have cap : (10:ℝ) ≤ m := (u.scale.constant (by norm_num)).trans
    ((u.scale.mono (show η ξ ≤ 1-η ξ by unfold η; linarith only [u.scale.small])).trans
      u.layer.mlo)
  exact_mod_cast cap

theorem square : 100*(4*s^2) ≤ m := by
  have e := u.scale.erase_scaled u.layer (t := 4) (by have := u.scale.loglo; omega)
  exact e

variable (r : Fresh.Run q front) (W : Terminal.Selection r.E (Fresh.target q) ξ k m)
    (O : Terminal.Exterior r.O ξ k m)

theorem dropped : 100*(W.drop O).card ≤ m := by
  have e := W.drop_le O u.scale.terminal_large
  have small : 100*(k:ℝ)^(-ξ/3) ≤ 1 := by
    rw [← rpow_zero (k:ℝ)]
    apply u.scale.jump (by norm_num)
    unfold ClockBill.margin η
    linarith only [u.scale.pos]
  have paid := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m)
  rw [mul_one,mul_left_comm] at paid
  exact_mod_cast (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 100)).trans paid

theorem retained : 97*m ≤ 100*(candidates r W O).card := by
  have h₁ := Fresh.labels_add r.valid
  have h₂ := u.kept
  have h₃ := u.square
  have h₄ := u.dropped r W O
  have h₅ := u.groups.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have h₆ : (Fresh.labels q).card ≤ (candidates r W O).card + (W.drop O).card :=
    card_le_card_sdiff_add_card
  omega

theorem half : m ≤ 2*(candidates r W O).card := by
  have := u.retained r W O
  omega

theorem rows : 2*(m/10)+2 ≤ (candidates r W O).card := by
  have := u.half r W O
  have := u.ten
  omega

theorem bulky :
    6*Fintype.card V ≤ (Number.volume ξ k+1)*(candidates r W O).card :=
  sixth (u.scale.bulky u.layer u.mesh.order) (u.half r W O)

theorem occupied :
    6*(q.groups.card * receivers t.p.length q.g q.fixed.card + 2*q.total) ≤
      (Number.cap ξ k q.g+1)*(candidates r W O).card :=
  (sixth u.occupation (u.half r W O)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem occupied_lists :
    6*Fresh.lists q front (Fintype.card V) ≤
      (Number.cap ξ k q.g+1)*(candidates r W O).card :=
  (sixth u.slots (u.half r W O)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem payments (supply : (k:ℝ)^(1-η ξ/1000) ≤ b) :
    1000*((Fresh.stop q front).card +
      (r.O.filter fun e => e.1 ∈ candidates r W O).card +
      ((Terminal.missed r.E W.W).filter fun e => e.1 ∈ candidates r W O).card +
      Fresh.amount q front (Fintype.card V)) ≤ m*b := by
  let mass := (m:ℝ)*(k:ℝ)^(1-ξ/20)
  have up {x : ℝ} (le : x ≤ 1-ξ/20) : (m:ℝ)*(k:ℝ)^x ≤ mass :=
    mul_le_mul_of_nonneg_left (u.scale.mono le) (Nat.cast_nonneg _)
  have a := u.stops.trans (up (by linarith only [u.scale.pos]))
  have e := ((Nat.cast_le.mpr (card_le_card (outside_sub r W O))).trans O.loss).trans
    (up (by linarith only [u.scale.pos]))
  have f := (Nat.cast_le.mpr (card_le_card (inside_sub r W O))).trans W.loss
  have g := u.frontier.trans (up (by linarith only [u.scale.pos]))
  have cap := mul_le_mul_of_nonneg_left
    (u.scale.issue (z := 4000) (by norm_num) supply) (Nat.cast_nonneg m)
  have bound : 1000*((Fresh.stop q front).card +
      ((r.O.filter fun e => e.1 ∈ candidates r W O).card:ℝ) +
      ((Terminal.missed r.E W.W).filter fun e => e.1 ∈ candidates r W O).card +
      Fresh.amount q front (Fintype.card V)) ≤ (m:ℝ)*b := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add a e) f) g) (by norm_num : (0:ℝ) ≤ 1000)) ?_
    exact le_trans (le_of_eq (by unfold mass; ring)) cap
  exact_mod_cast bound

theorem costs (supply : (k:ℝ)^(1-η ξ/1000) ≤ b) :
    6*(∑ y ∈ candidates r W O, (r.cut W.W y).card) ≤ (b/10-1+1)*(candidates r W O).card :=
  sixth_cost ((Nat.mul_le_mul_left _ (r.total_cut W.W _ (candidates_sub r W O))).trans
    (u.payments r W O supply)) (u.half r W O)

end Budget
end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# Selecting the next physical rows

The common terminal set is retained. After discarding the exceptional
labels it is possible to reserve a further unit per row for its own base.
-/

namespace LargeTransversals.Upper.Cube.Screen
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}
    (a : Screen v)

theorem pick_of_budget (pay : Bisect.Budget a.q a.front ξ k v.m z.d.length v.groupsSet.card)
    (fam : Intersecting F) (supply : (k:ℝ)^(1-η ξ/1000) ≤ b.s)
    (W : Terminal.Selection a.r.E (Fresh.target a.q) ξ k v.m)
    (O : Terminal.Exterior a.r.O ξ k v.m) : Nonempty a.Pick := by
  have sub := Bisect.candidates_sub a.r W O
  obtain ⟨K,inside,size,limited,cost,volume,leave⟩ :=
    a.r.prune_private fam W.W _ sub (pay.occupied a.r W O) (pay.costs a.r W O supply)
      (pay.bulky a.r W O) (pay.rows a.r W O)
  exact ⟨⟨W.W,K,W.keeps,inside.trans sub,size,limited,cost,volume,leave⟩⟩

theorem pick (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (mass : Bisect.MassScale ξ k)
    (sep : a.q.Result (Fintype.card V) (bits k) a.front)
    (cut : ∀ g, (a.cut g).card ≤ Private.Input.amount (Fintype.card V)
      (mesh M z.d.length) v.labels.card v.fixed.card (Form.factor (bits k) 1))
    (W : Terminal.Selection a.r.E (Fresh.target a.q) ξ k v.m)
    (O : Terminal.Exterior a.r.O ξ k v.m) : Nonempty a.Pick :=
  a.pick_of_budget (a.freshBudget c num mass sep cut) c.global.intersect c.supply W O

end LargeTransversals.Upper.Cube.Screen

end

end

section

/-!
# From repeated dyadic crossings to disjoint physical intervals

A common node gives both orders in one target. Distinct nodes at one
depth have disjoint closed spans. If each span can meet at most one
foreign starting band, we can keep three of twelve branches avoiding
every other selected band.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset Search.Split

variable {E : Finset (ℕ × ℕ)} {target : ℕ → ℕ} {d j i a : ℕ}

/-- The two choices of landing for a label at one node. -/
structure Ends (E : Finset (ℕ × ℕ)) (target : ℕ → ℕ) (d j i : ℕ) where
  west : ℕ
  east : ℕ
  left : (i,west) ∈ E
  right : (i,east) ∈ E
  same : target west = target east
  first : sector d west = j
  last : sector d east = j
  lower : bit d west = false
  upper : bit d east = true

theorem Cross.ends (e : Cross E target d j i) : Nonempty (Ends E target d j i) := by
  obtain ⟨x,y,p,q,t,lo,hi,l,h⟩ := e
  exact ⟨⟨x,y,p,q,t,lo,hi,l,h⟩⟩

namespace Ends

variable (p : Ends E target d j i) (q : Ends E target d j a)

theorem before : p.west < q.east :=
  before_of_bits (p.first.trans q.last.symm) p.lower q.upper

theorem both : max p.west q.west < min p.east q.east :=
  max_lt (lt_min (p.before p) (p.before q)) (lt_min (q.before p) (q.before q))

theorem together (ord : Monotone target) : target p.west = target q.west :=
  le_antisymm ((ord (p.before q).le).trans_eq q.same.symm)
    ((ord (q.before p).le).trans_eq p.same.symm)

def span : Finset ℕ := Icc (min p.west q.west) (max p.east q.east)

theorem covers {x : ℕ} (h : x ∈ p.span q) :
    sector d x = j := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  apply le_antisymm
  · rcases le_max_iff.mp hi with h | h
    · exact (sector_mono d h).trans_eq p.last
    · exact (sector_mono d h).trans_eq q.last
  · rcases min_le_iff.mp lo with h | h
    · exact p.first.symm.le.trans (sector_mono d h)
    · exact q.first.symm.le.trans (sector_mono d h)

theorem target_eq (ord : Monotone target) {x : ℕ} (h : x ∈ p.span q) :
    target x = target p.west := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  have e := p.together q ord
  apply le_antisymm
  · rcases le_max_iff.mp hi with h | h
    · exact (ord h).trans_eq p.same.symm
    · exact (ord h).trans_eq (e.trans q.same).symm
  · rcases min_le_iff.mp lo with h | h
    · exact ord h
    · exact e.le.trans (ord h)

theorem disjoint {b u v : ℕ} (r : Ends E target d b u) (s : Ends E target d b v)
    (ne : j ≠ b) : Disjoint (p.span q) (r.span s) :=
  disjoint_left.mpr fun _ x y => ne ((p.covers q x).symm.trans (r.covers s y))

theorem apart {b u v : ℕ} (r : Ends E target d b u) (s : Ends E target d b v)
    (lt : j < b) : max p.east q.east < min r.west s.west := by
  have split : ∀ x y, sector d x = j → sector d y = b → x < y := by
    intro x y eq eq'
    exact lt_of_not_ge fun yx =>
      lt.not_ge (eq'.symm.le.trans ((sector_mono d yx).trans_eq eq))
  exact max_lt (lt_min (split _ _ p.last r.first) (split _ _ p.last s.first))
    (lt_min (split _ _ q.last r.first) (split _ _ q.last s.first))

end Ends

theorem Cross.orders (p : Cross E target d j i) (q : Cross E target d j a)
    (ord : Monotone target) :
    ∃ x y u v, (i,x) ∈ E ∧ (i,y) ∈ E ∧ (a,u) ∈ E ∧ (a,v) ∈ E ∧
      max x u < min y v ∧ target x = target y ∧ target x = target u ∧
      target x = target v ∧
      ∀ w ∈ Icc (min x u) (max y v), sector d w = j ∧ target w = target x := by
  obtain ⟨l⟩ := p.ends
  obtain ⟨r⟩ := q.ends
  exact ⟨l.west,l.east,r.west,r.east,l.left,l.right,r.left,r.right,l.both r,
    l.same,l.together r ord,(l.together r ord).trans r.same,
    fun _ h => ⟨l.covers r h,l.target_eq r ord h⟩⟩

variable {α : Type*}

/-- A directed relation of outdegree at most one admits an independent
subset of any prescribed order at most one third the order of the set. -/
theorem keep_free (R : α → α → Prop)
    (one : ∀ x y z, R x y → R x z → y = z) (A : Finset α)
    (m : ℕ) (size : 3*m ≤ A.card) :
    ∃ B ⊆ A, B.card = m ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y := by
  classical
  induction m generalizing A with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    let outside (x : α) := A.filter (R x)
    let inside (x : α) := A.filter (fun y => R y x)
    have deg : ∀ x, (outside x).card ≤ 1 := fun x =>
      card_le_one.mpr fun _ a _ b => one x _ _ (mem_filter.mp a).2 (mem_filter.mp b).2
    have total : ∑ x ∈ A, (inside x).card ≤ A.card := by
      calc
        _ = ∑ x ∈ A, (outside x).card := by
          simp only [inside,outside,card_filter]
          rw [sum_comm]
        _ ≤ ∑ _ ∈ A, 1 := sum_le_sum (fun x _ => deg x)
        _ = _ := by simp
    obtain ⟨x,hx,low⟩ := A.exists_min_image (fun x => (inside x).card)
      (card_pos.mp (by omega))
    have few : (inside x).card ≤ 1 := by
      by_contra! big
      have tall : ∑ _ ∈ A, 2 ≤ ∑ y ∈ A, (inside y).card :=
        sum_le_sum fun y hy => (show 2 ≤ (inside x).card from big).trans (low _ hy)
      simp only [sum_const_nat (f := fun _ : α => 2) (fun _ _ => rfl)] at tall
      omega
    let kill := insert x (inside x ∪ outside x)
    have k : kill.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_union_le _ _).trans (Nat.add_le_add few (deg x))))
    obtain ⟨B,sub,bm,free⟩ := ih (A \ kill)
      ((show 3*m ≤ A.card-kill.card by omega).trans (le_card_sdiff _ _))
    have notin : x ∉ B := fun h => (mem_sdiff.mp (sub h)).2 (mem_insert_self _ _)
    refine ⟨insert x B,insert_subset hx (sub.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem notin,bm]
    intro y hy z hz ne hit
    rcases mem_insert.mp hy with rfl | by'
    · have hz' := sub ((mem_insert.mp hz).resolve_left ne.symm)
      exact (mem_sdiff.mp hz').2 (mem_insert_of_mem (mem_union_right _
        (mem_filter.mpr ⟨(mem_sdiff.mp hz').1,hit⟩)))
    rcases mem_insert.mp hz with rfl | bz
    · have hy' := sub by'
      exact (mem_sdiff.mp hy').2 (mem_insert_of_mem (mem_union_left _
        (mem_filter.mpr ⟨(mem_sdiff.mp hy').1,hit⟩)))
    exact free _ by' _ bz ne hit

theorem pick_three (R : Fin 12 → Fin 12 → Prop)
    (one : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : Fin 3 ↪ Fin 12, ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  obtain ⟨B,_,eq,free⟩ := keep_free R one univ 3 (by simp)
  let f := B.orderEmbOfCardLe eq.ge
  exact ⟨f.toEmbedding,fun i j ne => free _ (B.orderEmbOfCardLe_mem eq.ge i)
    _ (B.orderEmbOfCardLe_mem eq.ge j) (f.injective.ne ne)⟩

end LargeTransversals.Upper.Cube.Bisect

end
