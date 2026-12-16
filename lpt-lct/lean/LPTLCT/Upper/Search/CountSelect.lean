module

public import LPTLCT.Upper.Search.FormPorts
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

section

noncomputable section

/-!
# Data of a first-arrival comparison

The local search always has increasing starting intervals.
The comparison reads the previous generation forwards. Its coordinates
therefore agree with the local ones only for the first search.
The stored physical histories use the original orientation throughout.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Shape

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g d cap k : ℕ}

/-- In the comparison coordinates the previous windows point forwards. -/
structure Previous (V : Type*) where
  parents : ℕ → Finset ℕ
  anchors : ℕ → Inherit.Band
  area : ℕ → Finset V

def Previous.empty (V : Type*) : Previous V :=
  ⟨fun _ => ∅,fun _ => ⟨0,0,0⟩,fun _ => ∅⟩

def sight (ini rev : Bool) := if ini then rev else !rev

def previousRoots (ini : Bool) (X : Finset ℕ) (old : Previous V) : Finset ℕ :=
  if ini then X else X.biUnion old.parents

def Active (C : Config t) (ini : Bool) := keys ini t.p.length C.labels

def current (A : State C) (W : ℕ → Window) (ini : Bool) (i : ℕ) :=
  area A W (view ini t.p.length i)

def SingleBlock (C : Config t) (x : ℕ) : Prop :=
  ∀ y ≤ t.p.length, C.block y = C.block x → y = x

/-- Labels whose entire starting band meets this receiver. -/
def starters (C : Config t) (W : ℕ → Window) (ini : Bool) (b : ℕ) : Finset ℕ := by
  classical
  exact (Active C ini).filter fun i =>
    ∃ x ∈ (windows ini t.p.length W i).points, grid ini t.p.length C.block x = b

/-- Current ownership is tested against whole areas, including
the initial portions and the ordinary ranges. -/
def scene (A : State C) (W : ℕ → Window) (base : Track G P σ) (frame : Inherit.Frame base)
    (old : Previous V) (ini rev : Bool) : Form.Scene where
  block := grid ini t.p.length C.block
  starts := starters C W ini
  owner := fun x => (Active C ini).filter fun i =>
    base.p.getVert (Pattern.flip (sight ini rev) base.p.length x) ∈ current A W ini i
  prior := fun x => if ini then ∅ else ((Active C ini).biUnion old.parents).filter fun p =>
    base.p.getVert (Pattern.flip (sight ini rev) base.p.length x) ∈ old.area p
  parents := old.parents
  detour := fun p => frame.rank (Pattern.flip (sight ini rev) base.p.length p)

/-- Parameters applying only to the current labels, in the local order. -/
structure Geometry (C : Config t) (B : Barriers) (W : ℕ → Window) (g d cap k : ℕ) : Prop
    extends Core C B W g where
  shortBlock : 50 * g ≤ d
  narrow : ∀ i ∈ C.labels, 50 * ((W i).hi - i) ≤ d
  covered : ∀ i ∈ C.labels, C.T + ((W i).hi - (W i).lo) + 2 ≤ cap
  single : ∀ i ∈ C.labels, SingleBlock C i
  length : t.p.length < 2 ^ k

/-- Static conditions at the parent side. All quantified parent names
are in the comparison coordinates, as are the input anchors. -/
structure Stage (C : Config t) (B : Barriers) (W : ℕ → Window) (g : ℕ)
    (base : Track G P σ) (frame : Inherit.Frame base) (old : Previous V)
    (ini rev : Bool) (d cap k : ℕ) : Prop extends Geometry C B W g d cap k where
  reading : t = if rev then base.reverse else base
  roots : ∀ p ∈ previousRoots ini (Active C ini) old,
    Pattern.flip (sight ini rev) base.p.length p ∈ frame.roots
  miss : Disjoint P C.D
  reserved : ∀ v ∈ frame.reserve, v ∉ C.D → v ∈ C.stop
  unreserved : ∀ i ∈ C.labels, Disjoint (t.span i (W i).hi) frame.reserve
  tails : ∀ p ∈ previousRoots ini (Active C ini) old,
    ∀ v ∈ frame.tail (Pattern.flip (sight ini rev) base.p.length p),
      v ∉ P → v ∉ C.D → v ∈ C.stop
  bands : ini = false → Bands ((Active C ini).biUnion old.parents) old.anchors
    true t.p.length d
  past : ini = false → Form.Areas base frame C.D (sight ini rev)
    ((Active C ini).biUnion old.parents) old.anchors old.area
  stationary : ini = false → ∀ p ∈ (Active C ini).biUnion old.parents,
    SingleBlock C (view ini t.p.length p)
  stopped : ini = false → ∀ p ∈ (Active C ini).biUnion old.parents,
    ∀ v ∈ old.area p, v ∉ C.D → v ∈ C.stop
  separate : ini = false → ∀ i ∈ C.labels, ∀ p ∈ (Active C ini).biUnion old.parents,
    Disjoint (t.span i (W i).hi) (old.area p)
  sectors : ini = false → Nonempty (Form.Sectors (Active C ini) old.parents)
  options : ini = false → ∀ i ∈ Active C ini, Form.demand k 1 ≤ (old.parents i).card
  gate : ini = false → ∀ i ∈ Active C ini, ∀ p ∈ old.parents i,
    ∃ job, Inherit.Registered base
      (Form.reflectBand (sight ini rev) base.p.length (old.anchors p)) (old.area p)
      (Pattern.flip (sight ini rev) base.p.length i) cap job ∧
      Form.OffTails base frame (sight ini rev) (previousRoots ini (Active C ini) old) job

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Static inputs from an older generation

The supplied bands and parents have original coordinates. Their
comparison coordinates read that generation forwards, hence use
the opposite of the current reversal flag.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {frame : Inherit.Frame base}
    {B : Barriers} {W : ℕ → Window} {g d cap k : ℕ}

/-- The previous supply in comparison coordinates. -/
def Previous.ofSupply (S : Inherit.Supply base frame D cap) (rev : Bool) : Previous V where
  parents i := (S.parents (Pattern.flip (!rev) base.p.length i)).image
    (Pattern.flip (!rev) base.p.length)
  anchors p := Form.reflectBand (!rev) base.p.length (S.band (Pattern.flip (!rev) base.p.length p))
  area p := S.area (Pattern.flip (!rev) base.p.length p)

/-- The supply already records its histories. No further assumptions
on a later search or on the activated labels are needed. -/
structure Supplied (C : Config t) (B : Barriers) (W : ℕ → Window) (g d cap k : ℕ)
    (S : Inherit.Supply base frame C.D cap) (rev : Bool) : Prop
    extends Geometry C B W g d cap k where
  reading : t = if rev then base.reverse else base
  miss : Disjoint P C.D
  reserved : ∀ v ∈ frame.reserve, v ∉ C.D → v ∈ C.stop
  unreserved : ∀ i ∈ C.labels, Disjoint (t.span i (W i).hi) frame.reserve
  stopped : ∀ p ∈ S.pool, ∀ v ∈ S.area p, v ∉ C.D → v ∈ C.stop
  separate : ∀ i ∈ C.labels, ∀ p ∈ S.pool, Disjoint (t.span i (W i).hi) (S.area p)
  stationary : ∀ p ∈ S.pool, SingleBlock C (Pattern.flip rev base.p.length p)
  direction : ∀ p ∈ S.pool, (S.band p).Directed rev
  width : ∀ p ∈ S.pool, 50 * ((S.band p).hi - (S.band p).lo) ≤ d
  sectors : Nonempty (Form.Sectors (Active C false) (Previous.ofSupply S rev).parents)
  many : ∀ i ∈ C.labels, Form.demand k 1 ≤ (S.parents (Pattern.flip rev base.p.length i)).card

/-- The initial ground frame has no earlier reservations. -/
theorem initial_stage {frame : Inherit.Frame t}
    (q : Geometry C B W g d cap k) (roots : C.labels ⊆ frame.roots)
    (miss : Disjoint P C.D) (empty : frame.reserve = ∅)
    (tails : ∀ i ∈ C.labels, ∀ v ∈ frame.tail i, v ∉ P → v ∉ C.D → v ∈ C.stop) :
    Stage C B W g t frame (Previous.empty V) true false d cap k := by
  have e : Active C true = C.labels := by
    change C.labels.image (fun i => i) = C.labels
    exact image_id
  refine ⟨q,rfl,?_,miss,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    change p ∈ Active C true at hp
    exact roots (e ▸ hp)
  · simp [empty]
  · simp [empty]
  · intro p hp
    change p ∈ Active C true at hp
    exact tails p (e ▸ hp)
  all_goals intro h; contradiction

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Taking a time slice

A first arrival at time d + 1 and an unsent earlier tag can be
counted by the same interval. Its length is at most the waiting
charge plus one.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates}

/-- Each vertex is charged to its unique label, if it has not retired. -/
def boundary (A : State C) (d : ℕ) : Finset V :=
  A.owned.filter fun v => A.time v ≤ d+1 ∧ d < A.send v

def front (A : State C) (i d : ℕ) : Finset V :=
  (boundary A d).filter fun v => A.owner v = i

theorem front_sum_le (A : State C) (d : ℕ) :
    ∑ i ∈ A.active, (front A i d).card ≤ (boundary A d).card := by
  unfold front
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem sum_boundary (A : State C) (U : Finset ℕ) :
    ∑ d ∈ U, (boundary A d).card ≤
      (∑ v ∈ A.owned, (A.send v - A.time v)) + A.owned.card := by
  unfold boundary
  simp only [card_filter]
  rw [sum_comm,card_eq_sum_ones (s := A.owned),← sum_add_distrib]
  refine sum_le_sum ?_
  intro v _
  rw [← card_filter]
  have hs : U.filter (fun d => A.time v ≤ d+1 ∧ d < A.send v) ⊆
      Ico (A.time v - 1) (A.send v) := by
    intro d hd
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨by omega,hi⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

private theorem sum_delay (rec : A.Recorded) :
    ∑ v ∈ A.owned, (A.send v - A.time v) ≤
      ∑ e ∈ A.slots, ∑ x ∈ A.tags e.1 e.2,
        (Clock.depart (A.tags e.1 e.2) A.stamp C.T x - A.stamp x) := by
  let R := A.owned.filter fun v => v ∈ P ∧ v ∉ C.starts
  let J := fun e : ℕ × ℕ => (A.tags e.1 e.2).image t.p.getVert
  let f := fun v => A.send v - A.time v
  have delay : ∑ v ∈ R, f v = ∑ v ∈ A.owned, f v := by
    apply sum_filter_of_ne
    intro v _ hn
    by_contra h
    unfold f at hn
    rw [A.send_eq_time (by tauto), Nat.sub_self] at hn
    exact hn rfl
  have sub : R ⊆ A.slots.biUnion J := by
    intro v hv
    obtain ⟨hm,hp,hs⟩ := mem_filter.mp hv
    have tag : t.idx v ∈ A.tags (A.owner v) (C.slot (t.idx v)) :=
      State.mem_tags.mpr ⟨State.coords_mem hm hp hs,rfl⟩
    exact mem_biUnion.mpr ⟨(_, _), State.mem_slots.mpr ⟨(rec.valid _ hm).1,_,tag⟩,
      mem_image.mpr ⟨_,tag,t.getVert_idx hp⟩⟩
  have dis : (A.slots : Set (ℕ × ℕ)).PairwiseDisjoint J := by
    rintro ⟨i,s⟩ _ ⟨j,u⟩ _ ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    have eq : y = x := t.hp.getVert_injOn
      (State.mem_coords.mp (State.mem_tags.mp hy).1).1
      (State.mem_coords.mp (State.mem_tags.mp hx).1).1 e
    subst y
    exact rec.apart i s j u ne x (Clock.inRange_of_mem hx) (Clock.inRange_of_mem hy)
  refine delay.ge.trans ((sum_le_sum_of_subset sub).trans ?_)
  rw [sum_biUnion dis]
  refine sum_le_sum fun e _ => ?_
  unfold J
  rw [sum_image]
  · refine sum_le_sum fun x hx => ?_
    unfold f
    rw [State.send_eq_depart hx]
    exact le_rfl
  · intro x hx y hy
    exact t.hp.getVert_injOn (State.mem_coords.mp (State.mem_tags.mp hx).1).1
      (State.mem_coords.mp (State.mem_tags.mp hy).1).1

variable [Fintype V]

theorem Budget.length (b : Budget C F B r) : t.p.length + 1 ≤ r.n :=
  t.card.ge.trans ((card_le_univ _).trans b.size)

theorem waiting_le (budget : Budget C F B r) (test : Tests A B r)
    (slotRate : A.slots.card ≤ r.slots) (U : Finset ℕ) :
    ∑ d ∈ U, (boundary A d).card ≤ r.waiting := by
  let tags := fun e : ℕ × ℕ => A.tags e.1 e.2
  have bound : ∀ e ∈ A.slots, ∀ x ∈ tags e, x ≤ r.n :=
    fun _ _ _ hx => (State.mem_coords.mp (State.mem_tags.mp hx).1).1.trans
      ((Nat.le_succ _).trans budget.length)
  have apart : Clock.Apart A.slots tags := by
    rintro ⟨i,s⟩ _ ⟨j,u⟩ _
    exact test.safe.apart i s j u
  refine (sum_boundary A U).trans (Nat.add_le_add ?_ ((card_le_univ _).trans budget.size))
  refine (sum_delay test.safe.toRecorded).trans
    ((Clock.sum_depart_le bound apart A.stamp C.T).trans ?_)
  rw [budget.horizon]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ slotRate) le_rfl

theorem slice (budget : Budget C F B r) (test : Tests A B r)
    (slotRate : A.slots.card ≤ r.slots) (pos : 0 < r.T) :
    ∃ d, C.T / 2 ≤ d ∧ d < C.T ∧
      r.T * (∑ i ∈ A.active, (front A i d).card) ≤ 2 * r.waiting := by
  let U := Ico (C.T / 2) C.T
  have eq := budget.horizon
  have ne : U.Nonempty := ⟨C.T/2,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨d,hd,least⟩ := U.exists_min_image (fun z => (boundary A z).card) ne
  have avg : U.card * (boundary A d).card ≤ r.waiting := by
    rw [← sum_const_nat (f := fun _ : ℕ => (boundary A d).card) (fun _ _ => rfl)]
    exact (sum_le_sum least).trans (waiting_le budget test slotRate U)
  have span : r.T ≤ 2 * U.card := by unfold U; rw [Nat.card_Ico]; omega
  refine ⟨d,(mem_Ico.mp hd).1,(mem_Ico.mp hd).2,
    (Nat.mul_le_mul span (front_sum_le A d)).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ avg

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# The cost of removing contacts

Only actual contacts are deleted. In a protected receiver, their cost
is at most the cost of the entire prefix. This accounting never requires
the prefix itself to be disjoint from the surviving cells.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {pool : Finset ℕ} {d i : ℕ} {v : V}

def rail (t : Track G P σ) (Q : Clear.Points) (i : ℕ) : Finset V :=
  (Q.filter fun e => e.1 = i).image fun e => t.p.getVert e.2

def unpaid (Q : Clear.Points) (pool : Finset ℕ) : Clear.Points :=
  Q.filter fun e => e.2 ∉ pool

def fixedCut (A : State C) (d : ℕ) (pool : Finset ℕ) (i : ℕ) : Finset V :=
  C.ban i ∪ (C.I i ∩ C.stop) ∪ off A i d ∪ rail t (unpaid (A.contacts d) pool) i

def cut (A : State C) (d : ℕ) (pool : Finset ℕ) (i : ℕ) : Finset V :=
  fixedCut A d pool i ∪ front A i d

theorem mem_rail {Q : Clear.Points} :
    v ∈ rail t Q i ↔ ∃ x, (i,x) ∈ Q ∧ t.p.getVert x = v := by
  constructor
  · intro h
    obtain ⟨⟨a,x⟩,ha,hx⟩ := mem_image.mp h
    obtain ⟨h,e⟩ := mem_filter.mp ha
    exact ⟨x, (show a = i from e) ▸ h, hx⟩
  · rintro ⟨x,h,e⟩
    exact mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨h,rfl⟩,e⟩

theorem mem_off :
    v ∈ off A i d ↔ v ∈ C.stop ∧ v ∉ P ∧ ∃ u, A.Offer i d u v := by
  classical
  exact mem_filter

theorem mem_cut :
    v ∈ cut A d pool i ↔
      (((v ∈ C.ban i ∨ v ∈ C.I i ∩ C.stop) ∨ v ∈ off A i d) ∨
         v ∈ rail t (unpaid (A.contacts d) pool) i) ∨ v ∈ front A i d := by
  simp only [cut, fixedCut, mem_union]

variable [Fintype V]

theorem h_cover_le {ι : Type*} (S : Finset ι) (f : ι → Finset V) (F : Set (Finset V))
    (D : Finset V) : h F D (S.biUnion f) ≤ ∑ i ∈ S, h F D (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (h_union_le _ _ _ _).trans (Nat.add_le_add_left ih _)

theorem rail_simple (L : Finset ℕ) (Q : Clear.Points) (F : Set (Finset V)) (D : Finset V)
    (t : Track G P σ) :
    ∑ i ∈ L, h F D (rail t Q i) ≤ Q.card := by
  refine (sum_le_sum (fun i _ => (h_le_card F D (rail t Q i)).trans card_image_le)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem rail_weight (L : Finset ℕ) {Q : Clear.Points} (budget : Budget C F B r)
    (pref : ∀ e ∈ Q, C.block e.2 ∈ B.pref) (bounds : ∀ e ∈ Q, e.2 ≤ t.p.length) :
    ∑ i ∈ L, h F C.D (rail t Q i) ≤ (Clear.pairs Q C.block).card * r.prefixCost := by
  let M := Clear.pairs Q C.block
  let region := fun e : ℕ × ℕ => blockSet C e.2
  have each : ∀ i, h F C.D (rail t Q i) ≤
      (M.filter fun e => e.1 = i).card * r.prefixCost := by
    intro i
    let S := M.filter fun e => e.1 = i
    have sub : rail t Q i ⊆ S.biUnion region := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_rail.mp hv
      exact mem_biUnion.mpr ⟨(i,C.block x),
        mem_filter.mpr ⟨Clear.mem_pairs.mpr ⟨x,hx,rfl⟩,rfl⟩,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_Iic.mpr (bounds _ hx),rfl⟩,rfl⟩⟩
    refine (h_mono F C.D sub).trans ((h_cover_le _ _ _ _).trans ?_)
    rw [← sum_const_nat (f := fun _ : ℕ × ℕ => r.prefixCost) (fun _ _ => rfl)]
    refine sum_le_sum ?_
    rintro ⟨j,b⟩ he
    obtain ⟨x,hx,rfl⟩ := Clear.mem_pairs.mp (mem_filter.mp he).1
    exact budget.charged _ (pref _ hx)
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [← sum_mul,sum_card_fiberwise_eq_card_filter]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem unpaid_sum (budget : Budget C F B r) (cap : Capture (A.contacts d) C.block B r pool)
    (ordinary : (others (A.contacts d) C.block B pool).card ≤ r.ordinary) :
    ∑ i ∈ A.active, h F C.D (rail t (unpaid (A.contacts d) pool) i) ≤
      r.ordinary + r.first r.prefixBlocks * r.prefixCost := by
  let X := others (A.contacts d) C.block B pool
  let Y := protectedHits (A.contacts d) C.block B pool
  have sub : ∀ i, rail t (unpaid (A.contacts d) pool) i ⊆ rail t X i ∪ rail t Y i := by
    intro i v hv
    obtain ⟨x,hx,rfl⟩ := mem_rail.mp hv
    obtain ⟨h,hp⟩ := mem_filter.mp hx
    rw [mem_union]
    by_cases hh : C.block x ∈ B.pref
    · exact Or.inr (mem_rail.mpr ⟨x,mem_filter.mpr ⟨h,hp,hh⟩,rfl⟩)
    · exact Or.inl (mem_rail.mpr ⟨x,mem_filter.mpr ⟨h,hp,hh⟩,rfl⟩)
  refine (sum_le_sum (fun i _ => (h_mono F C.D (sub i)).trans (h_union_le _ _ _ _))).trans ?_
  rw [sum_add_distrib]
  refine Nat.add_le_add ((rail_simple _ _ _ _ _).trans ordinary) ?_
  refine (rail_weight _ (Q := Y) budget (fun _ he => (mem_filter.mp he).2.2) ?_).trans
    (Nat.mul_le_mul_right _ cap.protectedHits)
  rintro ⟨i,x⟩ he
  exact (State.mem_contacts.mp (mem_filter.mp he).1).2.1

theorem starts_sum (budget : Budget C F B r) (A : State C) :
    ∑ i ∈ A.active, h F C.D (C.I i ∩ C.stop) ≤ r.wall := by
  let miss := fun i => C.I i ∩ C.stop
  have dis : (A.active : Set ℕ).PairwiseDisjoint miss := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact ne (budget.setup.unique i (State.mem_active.mp hi).1 j (State.mem_active.mp hj).1 v
      (mem_inter.mp hv).1 (mem_inter.mp hw).1)
  have sub : A.active.biUnion miss ⊆ C.starts ∩ C.stop := by
    intro v hv
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hv
    obtain ⟨h,g⟩ := mem_inter.mp hm
    exact mem_inter.mpr ⟨Config.mem_starts.mpr ⟨i,(State.mem_active.mp hi).1,h⟩,g⟩
  refine (sum_le_sum (fun i _ => h_le_card F C.D (miss i))).trans ?_
  rw [← card_biUnion dis]
  exact (card_le_card sub).trans budget.starts

theorem off_sum (F : Set (Finset V)) (test : Tests A B r) (hd : d < C.T) :
    ∑ i ∈ A.active, h F C.D (off A i d) ≤ r.wall := by
  have dis : (A.active : Set ℕ).PairwiseDisjoint (fun i => off A i d) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨hs,hp,u,hu⟩ := mem_off.mp hy
    obtain ⟨_,_,v,hv⟩ := mem_off.mp hz
    exact ne (test.safe.off_unique _ hd _ hi _ hj _ _ _ hu hv hp hs)
  refine (sum_le_sum (fun i _ => h_le_card F C.D (off A i d))).trans ?_
  rw [← card_biUnion dis]
  exact test.exterior _ hd

theorem fixed_sum (budget : Budget C F B r) (test : Tests A B r) (hd : d < C.T)
    (cap : Capture (A.contacts d) C.block B r pool)
    (ordinary : (others (A.contacts d) C.block B pool).card ≤ r.ordinary) :
    ∑ i ∈ A.active, h F C.D (fixedCut A d pool i) ≤ r.fixed := by
  have each : ∀ i, h F C.D (fixedCut A d pool i) ≤
      h F C.D (C.ban i) + h F C.D (C.I i ∩ C.stop) + h F C.D (off A i d) +
        h F C.D (rail t (unpaid (A.contacts d) pool) i) := by
    intro i
    unfold fixedCut
    exact (h_union_le _ _ _ _).trans (Nat.add_le_add_right
      ((h_union_le _ _ _ _).trans (Nat.add_le_add_right (h_union_le _ _ _ _) _)) _)
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  simp only [sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((sum_le_sum_of_subset (filter_subset _ _)).trans budget.exclusions)
    (starts_sum budget A)) (off_sum F test hd)) (unpaid_sum budget cap ordinary)

theorem cut_sum (budget : Budget C F B r) (test : Tests A B r) (hd : d < C.T)
    (cap : Capture (A.contacts d) C.block B r pool)
    (ordinary : (others (A.contacts d) C.block B pool).card ≤ r.ordinary)
    (slice : r.T * (∑ i ∈ A.active, (front A i d).card) ≤ 2 * r.waiting) :
    r.T * (∑ i ∈ A.active, h F C.D (cut A d pool i)) ≤ r.bill := by
  have each : ∀ i, h F C.D (cut A d pool i) ≤
      h F C.D (fixedCut A d pool i) + (front A i d).card := fun _ =>
    (h_union_le _ _ _ _).trans (Nat.add_le_add_left (h_le_card _ _ _) _)
  refine (Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => each i))).trans ?_
  rw [sum_add_distrib,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (fixed_sum budget test hd cap ordinary)) slice

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# The surviving boundary

Every edge leaving a cell is either charged in the cut or has a
genuine offer at the selected time to a terminal in the common pool.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {pool : Finset ℕ} {d i x : ℕ} {u v : V}

theorem ban_subset (A : State C) (d : ℕ) (pool : Finset ℕ) (i : ℕ) :
    C.ban i ⊆ cut A d pool i := by
  intro v h
  exact mem_cut.mpr (Or.inl (Or.inl (Or.inl (Or.inl h))))

theorem issued (done : A.Recorded) (hi : i ∈ A.active) :
    C.I i \ cut A d pool i ⊆ A.cell i d := by
  intro v hv
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  have notStop : v ∉ C.stop :=
    fun s => hn (mem_cut.mpr (Or.inl (Or.inl (Or.inl (Or.inr (mem_inter.mpr ⟨hm,s⟩))))))
  have h := (State.mem_active.mp hi).1
  obtain ⟨own,owner,start⟩ := done.start _ h _ hm notStop
  have hstart : v ∈ C.starts := Config.mem_starts.mpr ⟨_,h,hm⟩
  refine State.mem_cell.mpr ⟨own,owner,?_⟩
  rw [A.send_eq_time (Or.inr hstart),start]
  exact Nat.zero_le _

theorem free (test : Tests A B r) (hd : d < C.T) (pool : Finset ℕ) (i : ℕ) :
    Disjoint (A.cell i d) (C.D ∪ cut A d pool i) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨own,e,time⟩ := State.mem_cell.mp hv
  obtain ⟨_,notStop,op,_⟩ := test.safe.valid _ own
  rw [e] at op
  rcases mem_union.mp hw with h | h
  · exact op.1 h
  rcases mem_cut.mp h with (((ban | miss) | ext) | rail) | next
  · exact op.2 ban
  · exact notStop (mem_inter.mp miss).2
  · exact notStop (mem_off.mp ext).1
  · obtain ⟨x,hx,rfl⟩ := mem_rail.mp rail
    exact test.safe.contact_out hd (mem_filter.mp hx).1 _ hv
  · exact Nat.not_lt_of_ge time (mem_filter.mp (mem_filter.mp next).1).2.2

theorem border (test : Tests A B r) (hd : d < C.T) (hi : i ∈ A.active)
    (hu : u ∈ A.cell i d) (adj : G.Adj u v) (pool : Finset ℕ) :
    v ∈ A.cell i d ∪ C.D ∪ cut A d pool i ∨
      ∃ x ∈ pool, A.Contact i d x ∧ t.p.getVert x = v := by
  by_cases h : v ∈ A.cell i d ∪ C.D ∪ cut A d pool i
  · exact Or.inl h
  have inside : v ∉ A.cell i d := fun a => h (mem_union_left _ (mem_union_left _ a))
  have miss : v ∉ cut A d pool i := fun a => h (mem_union_right _ a)
  have openV : C.Open i v :=
    ⟨fun a => h (mem_union_left _ (mem_union_right _ a)),fun a => miss (ban_subset _ _ _ _ a)⟩
  obtain ⟨hu,eu,tim⟩ := State.mem_cell.mp hu
  have offer : A.Offer i d u v := ⟨hu,eu,tim,adj,openV⟩
  have kind : v ∈ C.stop ∨ (v ∈ A.owned ∧ A.owner v ≠ i) := by
    by_cases hs : v ∈ C.stop
    · exact Or.inl hs
    obtain ⟨own,arr⟩ := test.safe.toDone.arrived hi offer hd hs
    refine Or.inr ⟨own,?_⟩
    intro ei
    have late : d < A.send v :=
      lt_of_not_ge fun a => inside (State.mem_cell.mpr ⟨own,ei,a⟩)
    exact miss (mem_cut.mpr (Or.inr
      (mem_filter.mpr ⟨mem_filter.mpr ⟨own,arr,late⟩,ei⟩)))
  have hp : v ∈ P := by
    by_contra no
    rcases kind with stop | ⟨own,ne⟩
    · exact miss (mem_cut.mpr (Or.inl (Or.inl (Or.inr (mem_off.mpr ⟨stop,no,u,offer⟩)))))
    · exact ne (test.safe.off_agree _ hd _ hi _ _ offer no own)
  have cont : A.Contact i d (t.idx v) := by
    unfold State.Contact
    rw [t.getVert_idx hp]
    exact ⟨t.idx_le hp,⟨u,offer⟩,kind⟩
  refine Or.inr ⟨t.idx v,?_,cont,t.getVert_idx hp⟩
  by_contra nh
  exact miss (mem_cut.mpr (Or.inl (Or.inr (mem_rail.mpr ⟨t.idx v,
    mem_filter.mpr ⟨State.mem_contacts.mpr ⟨hi,cont⟩,nh⟩,t.getVert_idx hp⟩))))

/-- In particular a retained contact has an actual last transmitting
vertex in the desired cell. -/
theorem contact_edge (ha : A.Contact i d x) :
    ∃ u ∈ A.cell i d, G.Adj u (t.p.getVert x) := by
  obtain ⟨u,h,e,paid,adj,_⟩ := ha.2.1
  exact ⟨u,State.mem_cell.mpr ⟨h,e,paid⟩,adj⟩

variable [Fintype V] {q loss volume : ℕ}

theorem Solution.in_bounds (s : Solution A F r q loss volume) (hx : x ∈ s.pool) :
    x ≤ t.p.length := by
  obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp (s.contacts hx)
  exact (State.mem_contacts.mp h).2.1

theorem Solution.outside (s : Solution A F r q loss volume) (hx : x ∈ s.pool) :
    t.p.getVert x ∉ C.D := by
  obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp (s.contacts hx)
  obtain ⟨_,offered⟩ := (State.mem_contacts.mp h).2.2.1
  exact offered.2.2.2.2.1

theorem Solution.total (s : Solution A F r q loss volume) (budget : Budget C F B r) :
    s.pool.card ≤ r.singles + r.occupied := by
  refine (s.sparse s.pool (Subset.refl _)).trans (Nat.add_le_add_left
    (Rates.first_mono (le_trans (card_le_card (image_mono C.block ?_)) budget.blocks)) _)
  exact fun _ hx => mem_Iic.mpr (s.in_bounds hx)

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Simultaneous pruning of the labels

There is no assumption on the distribution of row sizes or costs.
The containment exclusion uses only the intersecting property.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

theorem sixth {L : Finset ℕ} {f : ℕ → ℕ} {a m : ℕ}
    (bound : 6 * (∑ i ∈ L, f i) ≤ (a + 1) * m) :
    6 * (L.filter fun i => a < f i).card ≤ m := by
  let R := L.filter fun i => a < f i
  have lo : R.card * (a+1) ≤ ∑ i ∈ L, f i := by
    rw [← sum_const_nat (f := fun _ : ℕ => a+1) (fun _ _ => rfl)]
    exact (sum_le_sum (fun i hi => Nat.succ_le_of_lt (mem_filter.mp hi).2)).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
  rw [Nat.mul_comm (a+1) (6 * _),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 6 lo).trans bound

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {d : ℕ} {i j q loss volume : ℕ}

theorem sum_occupied (A : State C) :
    ∑ i ∈ C.labels, (A.occ i).card = A.occupied.card := by
  let labelsAt := fun i => (A.occ i).image fun b => (i,b)
  have apart : (C.labels : Set ℕ).PairwiseDisjoint labelsAt := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro p ha hb
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    obtain ⟨c,_,e⟩ := mem_image.mp hb
    exact ne (Prod.mk.inj e.symm).1
  unfold State.occupied
  rw [card_biUnion apart]
  exact sum_congr rfl (fun i _ => (card_image_of_injective (A.occ i)
    (fun _ _ h => (Prod.mk.inj h).2)).symm)

theorem disjoint_cells (A : State C) (d : ℕ) (ne : i ≠ j) :
    Disjoint (A.cell i d) (A.cell j d) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact ne ((State.mem_cell.mp hv).2.1.symm.trans (State.mem_cell.mp hw).2.1)

theorem mass_cells (A : State C) (d : ℕ) :
    ∑ i ∈ A.active, (A.cell i d).card ≤ A.owned.card := by
  have dis : (A.active : Set ℕ).PairwiseDisjoint (fun i => A.cell i d) :=
    fun _ _ _ _ h => disjoint_cells A d h
  rw [← card_biUnion dis]
  apply card_le_card
  intro v hv
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
  exact (State.mem_cell.mp h).1

variable [Fintype V]

theorem prune (fam : Intersecting F) (budget : Budget C F B r) (test : Tests A B r)
    (fits : r.Fits q loss volume) (e : ℕ → Finset V) (d : ℕ)
    (charge : r.T * (∑ i ∈ A.active, h F C.D (e i)) ≤ r.bill) :
    ∃ K ⊆ A.active, q ≤ K.card ∧ (∀ i ∈ K, h F C.D (e i) ≤ loss) ∧
      (∀ i ∈ K, (A.cell i d).card ≤ volume) ∧ (∀ i ∈ K, ∀ U ∈ F, ¬ U ⊆ A.cell i d) := by
  classical
  let R := C.labels.filter fun i => C.Z < (A.occ i).card
  let H := A.active.filter fun i => loss < h F C.D (e i)
  let M := A.active.filter fun i => volume < (A.cell i d).card
  let E := A.active.filter fun i => ∃ U ∈ F, U ⊆ A.cell i d
  have smallR : 6 * R.card ≤ r.m := by
    apply sixth
    rw [sum_occupied, budget.limit]
    exact (Nat.mul_le_mul_left 6 test.occupied).trans fits.retire
  have smallH : 6 * H.card ≤ r.m := by
    apply sixth
    apply Nat.le_of_mul_le_mul_left _ fits.time
    rw [Nat.mul_left_comm r.T 6]
    exact (Nat.mul_le_mul_left 6 charge).trans fits.costly
  have smallM : 6 * M.card ≤ r.m := by
    apply sixth
    exact (Nat.mul_le_mul_left 6 ((mass_cells A d).trans
      ((card_le_univ _).trans budget.size))).trans fits.bulky
  have smallE : E.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨U,hU,hUi⟩ := (mem_filter.mp hi).2
    obtain ⟨W,hW,hWj⟩ := (mem_filter.mp hj).2
    by_contra ne
    exact fam U hU W hW ((disjoint_cells A d ne).mono hUi hWj)
  let X := R ∪ H ∪ M ∪ E
  let K := C.labels \ X
  have left : q ≤ K.card := by
    have total : X.card ≤ R.card + H.card + M.card + E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have ha : C.labels.card ≤ K.card + X.card := card_le_card_sdiff_add_card
    have hb := budget.labels
    have hc := fits.enough
    omega
  have act : K ⊆ A.active := by
    intro i hi
    obtain ⟨h,hn⟩ := mem_sdiff.mp hi
    refine State.mem_active.mpr ⟨h,le_of_not_gt ?_⟩
    exact fun hg => hn (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨h,hg⟩))))
  refine ⟨K,act,left,?_,?_,?_⟩
  · intro i hi
    exact le_of_not_gt fun hg => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨act hi,hg⟩))))
  · intro i hi
    exact le_of_not_gt fun hg => (mem_sdiff.mp hi).2 (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨act hi,hg⟩)))
  · intro i hi U hU sub
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨act hi,U,hU,sub⟩))

end LargeTransversals.Upper.Search.Count

end

end
