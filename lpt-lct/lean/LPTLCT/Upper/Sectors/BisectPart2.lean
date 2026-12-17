module

public import LPTLCT.Upper.Sectors.StagePart2
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset

@[expose] public section

section

noncomputable section

/-!
# Mesh-sensitive accounting before selecting the surviving rows

A grid of mesh g costs a multiple of n/g + m, not a uniform bound
obtained by substituting the smallest possible g. Keeping this dependence
is important when multiplying the count of occupied targets by g.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset Search Filter Real

variable {ξ : ℝ} {k m n g s t f h X Y Z b C : ℕ}

/-- A bound with the integer mesh retained throughout. -/
def allowance (k n g m s : ℕ) :=
  s*(n/g+m)*(25000 * logK k^(Form.exponent+1))

structure Charges (k n m s g : ℕ) (A B P : ℕ) : Prop where
  grouped : A ≤ allowance k n g m s
  slots : B ≤ allowance k n g m s
  front : P ≤ allowance k n g m s

private theorem timed_count (pos : 0 < g) (large : 0 < m)
    (cube : n ≤ k^3) :
    2*((Nat.log 2 n + 1)*(4*n)+n)/g ≤ 26*(n/g+m)*logK k := by
  have logs := PickScale.log_le cube
  have hL : 1 ≤ logK k := Nat.succ_pos _
  have cover : n ≤ (n/g+m)*g := by
    have exact' := Nat.mod_add_div n g
    have small := Nat.mod_lt n pos
    rw [Nat.add_mul,Nat.mul_comm (n/g)]
    have lower : g ≤ m*g := Nat.le_mul_of_pos_left _ large
    omega
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 2*((3*logK k)*(4*((n/g+m)*g))+logK k*((n/g+m)*g)) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add
        (Nat.mul_le_mul logs (Nat.mul_le_mul_left _ cover))
        (cover.trans (Nat.le_mul_of_pos_left _ hL)))
    _ = _ := by ring

private theorem each_cut (pos : 0 < g) (large : 0 < m) (cube : n ≤ k^3)
    (fixed : f ≤ 10*m) (factor : C ≤ logK k^Form.exponent) :
    Private.Input.amount n g m f C ≤ 114*(n/g+m)*logK k^Form.exponent := by
  have hl : logK k ≤ logK k ^ Form.exponent :=
    (pow_one (logK k)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (by unfold Form.exponent; omega))
  have boxes : m+(2*(n/g)+1+2*f) ≤ 22*(n/g+m) := by omega
  unfold Private.Input.amount
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul boxes factor))
    ((timed_count pos large cube).trans (Nat.mul_le_mul_left _ hl))).trans_eq (by ring)

theorem mass_finite (pos : 0 < g) (large : 0 < m) (many : 1 ≤ s)
    (cube : n ≤ k^3) (fixed : f ≤ 10*m) (num : t ≤ s)
    (factor : C ≤ logK k^Form.exponent) (height : h ≤ 4*logK k)
    (total : X ≤ s*Private.Input.amount n g m f C)
    (union : Y ≤ X) (front : Z ≤ amount n g h t f X) :
    Charges k n m s g (t*receivers n g f+2*X) (receivers n g (f+Y+Z))
      (4*receivers n g (f+Y+Z)+2*((Nat.log 2 n+1)*(4*n)+n)/g) := by
  let L := logK k
  let D := L ^ Form.exponent
  let B := n/g + m
  let A := s*B*D
  have pl : 1 ≤ L := Nat.succ_pos _
  have pd : 1 ≤ D := Nat.pow_pos pl
  have small : B ≤ s*B := Nat.le_mul_of_pos_left _ many
  have next : s*B ≤ A := Nat.le_mul_of_pos_right _ pd
  have more : A ≤ A*L := Nat.le_mul_of_pos_right _ pl
  have cost : X ≤ 114*A :=
    total.trans ((Nat.mul_le_mul_left s (each_cut pos large cube fixed factor)).trans_eq
      (by unfold A B D L; ring))
  have base : receivers n g f ≤ 21*B := by unfold receivers B; omega
  have rows : t*receivers n g f ≤ 21*A := by
    exact (Nat.mul_le_mul num base).trans
      ((show s*(21*B) = 21*(s*B) from by ring).le.trans (Nat.mul_le_mul_left _ next))
  have times : 2*((Nat.log 2 n+1)*(4*n)+n)/g ≤ 26*(A*L) := by
    refine (timed_count pos large cube).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (small.trans next))
  have time' : ((Nat.log 2 n+1)*(4*n)+n)/g ≤ 26*(A*L) :=
    (Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans times
  have mid : receivers n g f + 3*X ≤ 363*A := by omega
  have roll : h*(receivers n g f + 3*X) ≤ 1452*(A*L) :=
    (Nat.mul_le_mul height mid).trans_eq (by unfold L; ring)
  have charged : Z ≤ 2972*(A*L) := by
    unfold amount lists at front
    omega
  have jump : receivers n g (f+Y+Z) = receivers n g f + 2*Y + 2*Z := by
    unfold receivers
    omega
  have big : allowance k n g m s = 25000*(A*L) := by
    unfold allowance A B D L
    rw [pow_succ]
    ring
  constructor <;> rw [big] <;> omega

/-- One additional numerical assumption, uniform across all stages. -/
structure MassScale (ξ : ℝ) (k : ℕ) : Prop where
  coefficient : ∀ d ≤ 4*logK k, Form.factor d 1 ≤ logK k ^ Form.exponent
  absorb : 25000 * (logK k : ℝ)^(Form.exponent+1) ≤ (k:ℝ)^(5*η ξ)

theorem eventually_mass (pos : 0 < ξ) : ∀ᶠ k : ℕ in atTop, MassScale ξ k := by
  filter_upwards [Form.eventually 1,ClockBill.eventually_polylog (Form.exponent + 1)
    25000 (show 0 < 5*η ξ by unfold η; positivity)] with k enough absorb
  exact ⟨fun d h => (enough d h).1,absorb⟩

theorem MassScale.control (ms : MassScale ξ k) (amount : b ≤ allowance k n g m s) :
    (b:ℝ) ≤ ((s*(n/g+m) : ℕ):ℝ) * (k:ℝ)^(5*η ξ) := by
  refine (Nat.cast_le.mpr amount).trans ?_
  unfold allowance
  rw [Nat.cast_mul,Nat.cast_mul _ (logK k ^ _),Nat.cast_ofNat,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ms.absorb (Nat.cast_nonneg _)

end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# The numerical input for pruning a fresh search

Keep the original number m of labels and s of groups. The stage may
already have lost some labels. Only the bound on this loss and the
individual search budgets enter here.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset Search SimpleGraph Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
    {ξ : ℝ} {k m d s b : ℕ}

structure Budget (q : Joint.Data t) (front : Finset V) (ξ : ℝ) (k m d s : ℕ) : Prop where
  scale : Number.Scale ξ k
  logarithm : MassScale ξ k
  layer : Number.Layer ξ k m s
  mesh : Number.Mesh ξ k (Fintype.card V) d q.g m
  many : 1 ≤ s
  groups : q.groups.card ≤ s
  kept : m ≤ q.labels.card + 4*s^2
  fixed : q.fixed.card ≤ 10*m
  wall : (q.wall.card:ℝ) ≤ m*(k:ℝ)^(1-ξ/8)
  privateCuts : ∀ a ∈ q.groups, (q.cut a).card ≤
    Private.Input.amount (Fintype.card V) q.g m q.fixed.card (Form.factor (bits k) 1)
  jointCut : front.card ≤ q.budget (Fintype.card V) (bits k)

namespace Budget

variable (u : Budget q front ξ k m d s)
include u

theorem raw : q.total ≤
    s * Private.Input.amount (Fintype.card V) q.g m q.fixed.card (Form.factor (bits k) 1) := by
  have le := sum_le_sum u.privateCuts
  rw [sum_const_nat (f := fun _ : ℕ =>
    Private.Input.amount (Fintype.card V) q.g m q.fixed.card (Form.factor (bits k) 1))
    (fun _ _ => rfl)] at le
  exact le.trans (Nat.mul_le_mul_right _ u.groups)

theorem charges :
    Charges k (Fintype.card V) m s q.g
      (q.groups.card * receivers (Fintype.card V) q.g q.fixed.card + 2*q.total)
      (Fresh.lists q front (Fintype.card V)) (Fresh.amount q front (Fintype.card V)) := by
  have e : bits k ≤ 4*logK k := by unfold bits; omega
  exact mass_finite (u.scale.mesh_pos u.mesh) (u.scale.labels_pos u.layer) u.many
    (u.scale.order_cube u.mesh.order) u.fixed u.groups (u.logarithm.coefficient _ e)
    e u.raw (show q.allCuts.card ≤ q.total from card_biUnion_le) u.jointCut

theorem occupation :
    100*(q.groups.card * receivers t.p.length q.g q.fixed.card + 2*q.total) ≤
      Number.cap ξ k q.g*m := by
  have space : t.p.length ≤ Fintype.card V :=
    (Nat.le_succ _).trans (t.card.ge.trans (card_le_univ _))
  have boxes : receivers t.p.length q.g q.fixed.card ≤
      receivers (Fintype.card V) q.g q.fixed.card := by
    have := Nat.div_le_div_right (c := q.g) space
    unfold receivers
    omega
  exact u.scale.retire_nat u.layer u.mesh (u.logarithm.control
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ boxes) _).trans u.charges.grouped))

theorem slots :
    100*Fresh.lists q front (Fintype.card V) ≤ Number.cap ξ k q.g*m :=
  u.scale.retire_nat u.layer u.mesh (u.logarithm.control u.charges.slots)

theorem payment (small : b ≤ allowance k (Fintype.card V) q.g m s) :
    (b:ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
  have a := u.scale
  have h := u.layer
  have e : (((Fintype.card V/q.g+m:ℕ):ℝ)) ≤ (k:ℝ)^(2-ξ+2*η ξ) := by
    rw [Nat.cast_add]
    refine (add_le_add (a.grid_nat u.mesh) h.mhi).trans ?_
    rw [← two_mul]
    apply a.jump (by norm_num)
    unfold ClockBill.margin
    linarith only [a.eta_pos]
  apply a.separator h
  refine (u.logarithm.control small).trans ?_
  rw [Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mul := mul_le_mul_of_nonneg_right e (rpow_pos_of_pos a.kpos (5*η ξ)).le
  rw [← rpow_add a.kpos] at mul
  exact mul.trans (a.mono (by linarith only [a.eta_pos]))

theorem frontier : (Fresh.amount q front (Fintype.card V):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) :=
  u.payment u.charges.front

theorem combined : ((q.allCuts.card + front.card : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
  refine (Nat.cast_le.mpr ?_).trans u.frontier
  unfold Fresh.amount Fresh.lists receivers
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem stops : ((Fresh.stop q front).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10) :=
  u.scale.stop_bound u.wall u.fixed u.combined
    ((Fresh.stop_card q front).trans_eq (by rw [Nat.add_assoc]))

end Budget
end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-! # Numerical budget of the actual positive generation -/

namespace LargeTransversals.Upper.Cube.Screen
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}
    (a : Screen v)

theorem freshBudget (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (mass : Bisect.MassScale ξ k)
    (sep : a.q.Result (Fintype.card V) (bits k) a.front)
    (cut : ∀ g, (a.cut g).card ≤ Private.Input.amount (Fintype.card V)
      (mesh M z.d.length) v.labels.card v.fixed.card (Form.factor (bits k) 1)) :
    Bisect.Budget a.q a.front ξ k v.m z.d.length v.groupsSet.card where
  scale := num
  logarithm := mass
  layer := v.size
  mesh := by
    have data := v.windows.mesh_input c.thresholds.ret num c.standard c.global
    change Number.Mesh ξ k (Fintype.card V) z.d.length (mesh M z.d.length) v.labels.card at data
    rw [v.label_count] at data
    exact data
  many := by
    obtain ⟨i,hi⟩ := a.r.inhabited
    exact card_pos.mpr ⟨_,a.groups (mem_image_of_mem _ hi)⟩
  groups := card_le_card a.groups
  kept := a.enough
  fixed := v.fixed_card.trans (Nat.mul_le_mul_right _ (show 4 ≤ 10 by decide))
  wall := v.budget.size
  privateCuts g _ := by
    have h := cut g
    rw [v.label_count] at h
    exact h
  jointCut := sep.small

end LargeTransversals.Upper.Cube.Screen

end

end

section

noncomputable section

/-!
# A cover for each pair of groups

A maximal matching of triples (site, left label, right label) suffices.
The same deleted labels and exceptional sites still work after restricting
to any subset of the incidences.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset

variable {α : Type*} [DecidableEq α]
    {R : α → ℕ → Prop} {group : ℕ → ℕ} {r s : ℕ}

abbrev Triple (α : Type*) := α × ℕ × ℕ

def Independent (M : Finset (Triple α)) : Prop :=
  Set.InjOn Prod.fst (M : Set (Triple α)) ∧
  Set.InjOn (fun p => p.2.1) (M : Set (Triple α)) ∧
  Set.InjOn (fun p => p.2.2) (M : Set (Triple α))

theorem Independent.insert {M : Finset (Triple α)} {p : Triple α}
    (h : Independent M) (x : p.1 ∉ M.image Prod.fst)
    (i : p.2.1 ∉ M.image (fun q => q.2.1)) (j : p.2.2 ∉ M.image (fun q => q.2.2)) :
    Independent (insert p M) := by
  have new : p ∉ (M : Set (Triple α)) := fun m => x (mem_image_of_mem _ m)
  unfold Independent
  rw [coe_insert,Set.injOn_insert new,Set.injOn_insert new,Set.injOn_insert new]
  exact ⟨⟨h.1,fun m => x (mem_image.mpr m)⟩,⟨h.2.1,fun m => i (mem_image.mpr m)⟩,
    ⟨h.2.2,fun m => j (mem_image.mpr m)⟩⟩

omit [DecidableEq α] in
theorem NoMatching.size (no : NoMatching R group r) {a b : ℕ} (ne : a ≠ b)
    {M : Finset (Triple α)} (ind : Independent M)
    (good : ∀ p ∈ M, R p.1 p.2.1 ∧ R p.1 p.2.2 ∧ group p.2.1 = a ∧ group p.2.2 = b) :
    M.card < r := by
  by_contra! bound
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card M from by simpa using bound)
  let z (k : Fin r) := (f k).val
  have mem (k : Fin r) : z k ∈ M := (f k).property
  have diff : Function.Injective z :=
    fun _ _ eq => f.injective (Subtype.ext eq)
  exact no a b ne (fun k => (z k).1) (fun k => (z k).2.1) (fun k => (z k).2.2)
    (fun u v eq => diff (ind.1 (mem u) (mem v) eq))
    (fun u v eq => diff (ind.2.1 (mem u) (mem v) eq))
    (fun u v eq => diff (ind.2.2 (mem u) (mem v) eq))
    (fun k => good _ (mem k))

theorem NoMatching.cover (no : NoMatching R group r)
    (labels : Finset ℕ) (sites : Finset α) (a b : ℕ) :
    ∃ D ⊆ labels, ∃ B ⊆ sites, D.card ≤ 2*r ∧ B.card ≤ r ∧
      ∀ x ∈ sites, ∀ i ∈ labels, ∀ j ∈ labels, R x i → R x j →
        group i = a → group j = b → a ≠ b → i ∉ D → j ∉ D → x ∈ B := by
  classical
  by_cases ab : a = b
  · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,
      fun _ _ _ _ _ _ _ _ _ _ ne => False.elim (ne ab)⟩
  let E := (sites ×ˢ (labels ×ˢ labels)).filter (fun p =>
    R p.1 p.2.1 ∧ R p.1 p.2.2 ∧ group p.2.1 = a ∧ group p.2.2 = b)
  let U := E.powerset.filter Independent
  have ne : U.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [Independent]
  obtain ⟨M,hM,best⟩ := U.exists_max_image card ne
  obtain ⟨hm,ind⟩ := mem_filter.mp hM
  have sub := mem_powerset.mp hm
  have bound := no.size ab ind (fun p hp => (mem_filter.mp (sub hp)).2)
  let left := M.image (fun p => p.2.1)
  let right := M.image (fun p => p.2.2)
  let B := M.image Prod.fst
  have mem (p : Triple α) (hp : p ∈ M) : p.1 ∈ sites ∧ p.2.1 ∈ labels ∧ p.2.2 ∈ labels := by
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp (sub hp)).1
    exact ⟨x,mem_product.mp y⟩
  refine ⟨left ∪ right,?_,B,?_,?_,card_image_le.trans bound.le,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem p hp).2.1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem p hp).2.2
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem p hp).1
  · rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans bound.le) (card_image_le.trans bound.le))
  · intro x hx i hi j hj xi xj ia jb _ di dj
    by_contra fresh
    let p : Triple α := (x,i,j)
    have add : p ∈ E :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hi,hj⟩⟩,xi,xj,ia,jb⟩
    have ok : Independent (insert p M) :=
      ind.insert fresh (fun h => di (mem_union_left _ h)) (fun h => dj (mem_union_right _ h))
    have le := best (insert p M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset add sub),ok⟩)
    have outside : p ∉ M := fun h => fresh (mem_image_of_mem Prod.fst h)
    rw [card_insert_of_notMem outside] at le
    omega

end LargeTransversals.Upper.Cube.Bisect

end

end

section

/-!
# Simultaneous deletion for all pairs of groups

The deleted set is fixed before any representative is selected. At all
ordinary sites the remaining supplier is unique. Each exceptional site
has at most one supplier from each group.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset

variable {α : Type*} [DecidableEq α] {R : α → ℕ → Prop} {group : ℕ → ℕ}
    {r s : ℕ} {E : Finset (ℕ × α)}

theorem Controlled.prune (ctrl : Controlled R group r) (groups labels : Finset ℕ)
    (sites : Finset α) (size : groups.card ≤ s) (used : ∀ i ∈ labels, group i ∈ groups) :
    ∃ D ⊆ labels, D.card ≤ 2*r*s^2 ∧
      ∀ M : Finset (ℕ × α), (∀ e ∈ M, e.1 ∈ labels ∧ e.1 ∉ D ∧ e.2 ∈ sites ∧ R e.2 e.1) →
        M.card ≤ (M.image Prod.snd).card + r*s^3 := by
  classical
  have each := fun a b => ctrl.small.cover labels sites a b
  choose del hdel exc hexc cost using each
  let pairs := groups ×ˢ groups
  let D := pairs.biUnion fun p => del p.1 p.2
  let B := pairs.biUnion fun p => exc p.1 p.2
  have pairs_le : pairs.card ≤ s^2 := by
    rw [pow_two]
    exact (card_product groups groups).le.trans (Nat.mul_le_mul size size)
  have dl : D ⊆ labels := by
    intro i hi
    obtain ⟨p,_,m⟩ := mem_biUnion.mp hi
    exact hdel _ _ m
  have dc : D.card ≤ 2*r*s^2 := by
    have b : D.card ≤ pairs.card * (2*r) :=
      card_biUnion_le_card_mul _ _ _ (fun p _ => (cost p.1 p.2).1)
    rw [Nat.mul_comm] at b
    exact b.trans (Nat.mul_le_mul_left _ pairs_le)
  have bc : B.card ≤ r*s^2 := by
    have b : B.card ≤ pairs.card * r :=
      card_biUnion_le_card_mul _ _ _ (fun p _ => (cost p.1 p.2).2.1)
    rw [Nat.mul_comm] at b
    exact b.trans (Nat.mul_le_mul_left _ pairs_le)
  have single : ∀ x ∈ sites, x ∉ B → ∀ i ∈ labels, ∀ j ∈ labels,
      i ∉ D → j ∉ D → R x i → R x j → i = j := by
    intro x hx safe i hi j hj di dj a b
    apply ctrl.same x i j a b
    by_contra ne
    have mem : (group i,group j) ∈ pairs := mem_product.mpr ⟨used i hi,used j hj⟩
    have miss : ∀ l, l ∉ D → l ∉ del (group i) (group j) :=
      fun l h m => h (mem_biUnion.mpr ⟨_,mem,m⟩)
    exact safe (mem_biUnion.mpr ⟨_,mem,(cost _ _).2.2 x hx i hi j hj a b rfl rfl ne
      (miss _ di) (miss _ dj)⟩)
  refine ⟨D,dl,dc,?_⟩
  intro M test
  let good (p : ℕ × α) := p.2 ∉ B
  have one : (M.filter good).card ≤ (M.image Prod.snd).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
    · rintro ⟨i,x⟩ a ⟨j,y⟩ b e
      change x = y at e
      subst y
      obtain ⟨hi,di,mem,ri⟩ := test _ (mem_filter.mp a).1
      obtain ⟨hj,dj,_,rj⟩ := test _ (mem_filter.mp b).1
      exact Prod.ext (single x mem (mem_filter.mp a).2 i hi j hj di dj ri rj) rfl
  have many : (M.filter (fun e => ¬good e)).card ≤ (B ×ˢ groups).card := by
    apply card_le_card_of_injOn (fun p : ℕ × α => (p.2,group p.1))
    · intro p hp
      obtain ⟨mem,h⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨not_not.mp h,used _ (test _ mem).1⟩
    · rintro ⟨i,x⟩ a ⟨j,y⟩ b e
      obtain ⟨eq,g⟩ := Prod.mk.inj e
      change x = y at eq
      subst y
      exact Prod.ext (ctrl.same x i j (test _ (mem_filter.mp a).1).2.2.2
        (test _ (mem_filter.mp b).1).2.2.2 g) rfl
  have le : (B ×ˢ groups).card ≤ r*s^3 := by
    rw [card_product, show r*s^3 = r*s^2*s by ring]
    exact Nat.mul_le_mul bc size
  have h := Nat.add_le_add one (many.trans le)
  rw [card_filter_add_card_filter_not] at h
  exact h

/-- The exterior version uses r = 3. The charge for all exceptional
vertices together is at most 3 s³. -/
theorem bounded_external (groups : Finset ℕ) (s r : ℕ)
    (size : groups.card ≤ s) (used : ∀ e ∈ E, group e.1 ∈ groups)
    (ctrl : Controlled (fun x i => (i,x) ∈ E) group r) :
    ∃ del ⊆ E.image Prod.fst, del.card ≤ 2*r*s^2 ∧
      ∀ Q ⊆ E, (Q.filter fun p => p.1 ∉ del).card ≤ (Q.image Prod.snd).card + r*s^3 := by
  have lm : ∀ i ∈ E.image Prod.fst, group i ∈ groups := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact used _ he
  obtain ⟨D,sub,num,applyD⟩ :=
    ctrl.prune groups _ (E.image Prod.snd) size lm
  refine ⟨D,sub,num,?_⟩
  intro Q subQ
  let M := Q.filter (fun p => p.1 ∉ D)
  have key : ∀ e ∈ M, e.1 ∈ E.image Prod.fst ∧ e.1 ∉ D ∧
      e.2 ∈ E.image Prod.snd ∧ (e.1,e.2) ∈ E := by
    intro e he
    obtain ⟨mem,miss⟩ := mem_filter.mp he
    have full := subQ mem
    exact ⟨mem_image_of_mem _ full,miss,mem_image_of_mem _ full,full⟩
  exact (applyD _ key).trans (Nat.add_le_add_right
    (card_le_card (image_mono _ (show M ⊆ Q from filter_subset _ _))) _)

end LargeTransversals.Upper.Cube.Bisect

end

section

/-!
# Thin labels before selecting representatives at terminals

Apply the maximal matching cover at each depth. This fixes all deleted
labels independently of later thinning. A pair of consecutive marks of
one label and target yields a crossing. At a given node the left mark
of such a pair is unique for that label, even across different targets.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset Search.Split

variable {E Q : Finset (ℕ × ℕ)} {group target : ℕ → ℕ} {s h r d : ℕ}

theorem final_or_split (small : ∀ e ∈ Q, e.2 < 2^h) {e : ℕ × ℕ} (he : e ∈ Q) :
    Final Q id target e ∨ ∃ d < h, ∃ p, Branch Q id target id d e p := by
  by_cases last : Final Q id target e
  · exact Or.inl last
  right
  unfold Final at last
  push Not at last
  let F := Q.filter fun p => e.1 = p.1 ∧ target e.2 = target p.2 ∧ e.2 < p.2
  obtain ⟨w,hw,hg,ht,le⟩ := last
  obtain ⟨p,hp,minimal⟩ := F.exists_min_image Prod.snd
    ⟨w,mem_filter.mpr ⟨hw,hg,ht,le⟩⟩
  obtain ⟨mem,grp,tgt,lt⟩ := mem_filter.mp hp
  obtain ⟨d,hd,node,bits⟩ := split_exists (small _ he) (small _ mem) lt.ne
  have east : bit d p.2 = true := by
    cases eq : bit d p.2
    · rw [eq] at bits
      exact False.elim (lt.asymm (before_of_bits node.symm eq bits))
    · rfl
  rw [east] at bits
  exact ⟨d,hd,p,he,mem,grp,tgt,lt,
    fun a ha g t later => minimal a (mem_filter.mpr ⟨ha,g,t,later⟩),node,bits,east⟩

def division (d : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,sector d e.2)

theorem split_injective (ord : Monotone target) {M : Finset (ℕ × ℕ)}
    (test : ∀ e ∈ M, ∃ p, Branch Q id target id d e p) : Set.InjOn (division d) M := by
  intro e he f hf eq
  obtain ⟨p,a⟩ := test e he
  obtain ⟨q,b⟩ := test f hf
  have label : e.1 = f.1 := (Prod.mk.inj eq).1
  have node : sector d e.2 = sector d f.2 := congrArg Prod.snd eq
  have tgt := a.common b node monotone_id ord
  obtain ⟨ex,fx⟩ := a.overlap b node monotone_id
  exact Prod.ext label (le_antisymm
    (le_of_not_gt (fun le => ex.not_ge (b.next e a.west label.symm tgt.symm le)))
    (le_of_not_gt (fun le => fx.not_ge (a.next f b.west label tgt le))))

theorem split_cross {e p : ℕ × ℕ} (b : Branch Q id target id d e p) :
    Cross Q target d (sector d e.2) e.1 := by
  have lab : e.1 = p.1 := b.grp
  exact ⟨e.2,p.2,b.west,(show (e.1,p.2) ∈ Q from by rw [lab]; exact b.east),
    b.tgt,rfl,b.node.symm,b.low,b.high⟩

theorem charge_le {B : ℕ} (ord : Monotone target) (small : ∀ e ∈ Q, e.2 < 2^h)
    (test : ∀ d < h, ∀ M : Finset (ℕ × ℕ),
      (∀ e ∈ M, ∃ p, Branch Q id target id d e p) → (M.image (division d)).card ≤ B) :
    Q.card ≤ (Q.image (fun p => (p.1,target p.2))).card + h*B := by
  classical
  let final := Q.filter (Final Q id target)
  let level (d : ℕ) := Q.filter fun e => ∃ p, Branch Q id target id d e p
  have sub : Q ⊆ final ∪ (range h).biUnion level := by
    intro e he
    rcases final_or_split (target := target) small he with a | ⟨d,hd,p⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he,a⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_range.mpr hd,mem_filter.mpr ⟨he,p⟩⟩)
  have first : final.card ≤ (Q.image (fun p => (p.1,target p.2))).card := by
    apply card_le_card_of_injOn (fun p => (p.1,target p.2))
    · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
    · intro e he f hf eq
      obtain ⟨a,b⟩ := mem_filter.mp he
      obtain ⟨c,d⟩ := mem_filter.mp hf
      obtain ⟨g,t⟩ := Prod.mk.inj eq
      exact Prod.ext g (le_antisymm (d _ a g.symm t.symm) (b _ c g t))
  have per : ∀ d ∈ range h, (level d).card ≤ B := by
    intro d hd
    have covered : ∀ e ∈ level d, ∃ p, Branch Q id target id d e p :=
      fun e he => (mem_filter.mp he).2
    exact (card_image_of_injOn (split_injective ord covered)).symm.le.trans
      (test d (mem_range.mp hd) _ covered)
  have upper := card_biUnion_le_card_mul (range h) level B per
  rw [card_range] at upper
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add first upper))

/-- Bisection with deletion. The estimate is simultaneous for all
subtables, in particular a representative table selected after deletion. -/
theorem bounded_pairs (groups : Finset ℕ) (s h r : ℕ)
    (size : groups.card ≤ s) (used : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (ctrl : ∀ d < h, Controlled (Cross E target d) group r) :
    ∃ del ⊆ E.image Prod.fst, del.card ≤ 2*r*s^2*h ∧
      ∀ Q ⊆ E, (Q.filter fun p => p.1 ∉ del).card ≤
        (Q.image (fun p => (p.1,target p.2))).card + h*((Q.image Prod.snd).card + r*s^3) := by
  let labels := E.image Prod.fst
  let sites (d : ℕ) := (E.image Prod.snd).image (sector d)
  have lab : ∀ i ∈ labels, group i ∈ groups := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact used _ he
  have each := fun d (hd : d < h) => (ctrl d hd).prune groups labels (sites d) size lab
  choose! del inside plan using each
  let D := (range h).biUnion del
  have inc : D ⊆ labels := by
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
  let U := F.filter (fun p => p.1 ∉ D)
  have sub : U ⊆ F := filter_subset _ _
  have all : U ⊆ E := sub.trans subF
  refine (charge_le (Q := U) (B := (F.image Prod.snd).card + r*s^3)
    ord (fun e mem => small e (all mem)) ?_).trans
    (Nat.add_le_add_right (card_le_card (image_mono _ sub)) _)
  intro d hd M test
  have take : ∀ p ∈ M.image (division d), p.1 ∈ labels ∧ p.1 ∉ del d ∧ p.2 ∈ sites d ∧
      Cross E target d p.2 p.1 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨q,b⟩ := test e he
    have mem := all b.west
    change e.1 ∈ labels ∧ e.1 ∉ del d ∧ sector d e.2 ∈ sites d ∧ Cross E target d (sector d e.2) e.1
    exact ⟨mem_image_of_mem _ mem,fun h => (mem_filter.mp b.west).2
      (mem_biUnion.mpr ⟨d,mem_range.mpr hd,h⟩),
      mem_image_of_mem _ (mem_image_of_mem _ mem),(split_cross b).mono all⟩
  have images : (M.image (division d)).image Prod.snd ⊆ (F.image Prod.snd).image (sector d) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨q,b⟩ := test e he
    exact mem_image_of_mem _ (mem_image_of_mem _ (sub b.west))
  exact ((plan d hd).2 _ take).trans
    (Nat.add_le_add_right ((card_le_card images).trans card_image_le) _)

end LargeTransversals.Upper.Cube.Bisect

end
