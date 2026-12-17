module

public import LPTLCT.Upper.Sectors.TerminalPart1
public import LPTLCT.Upper.Sectors.Separation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

section

/-!
# Bisection within targets

An occurrence is a pair of a label and an actual track coordinate.
The leaf map need only preserve the ordering of positions. It is used
on the full track, including obstacles, but the size estimates concern
only leaves with occurrences. The two applications take the first
record in a leaf, or a terminal itself in a singleton leaf.
-/

namespace LargeTransversals.Upper.Cube.Bisect

open Finset

variable {ι γ : Type*}

/-- One group cannot have two different labels in the same surviving
part of a target. -/
def One (Q : Finset (ι × ℕ)) (group : ι → γ) (target : ℕ → ℕ)
    (S : γ → Finset ℕ) : Prop :=
  ∀ i j a b, (i,a) ∈ Q → (j,b) ∈ Q → group i = group j → a ≤ b →
    target a = target b → Disjoint (Icc a b) (S (group i)) → i = j

/-- Two marks per group in a common target, across one division
between leaves. Each of the two orders is available. -/
def NoPair (Q : Finset (ι × ℕ)) (group : ι → γ) (target leaf : ℕ → ℕ)
    (S : γ → Finset ℕ) : Prop :=
  ∀ i j a b x y, (i,a) ∈ Q → (i,b) ∈ Q → (j,x) ∈ Q → (j,y) ∈ Q →
    group i ≠ group j → target a = target b → target a = target x → target a = target y →
    max (leaf a) (leaf x) < min (leaf b) (leaf y) →
    Disjoint (Icc (min a x) (max b y)) (S (group i) ∪ S (group j)) → False

/-- The two marks of the same group in a leaf necessarily have the same
label. Distinct groups may share a leaf. -/
def UniqueLeaf (Q : Finset (ι × ℕ)) (group : ι → γ) (leaf : ℕ → ℕ) : Prop :=
  ∀ i j a b, (i,a) ∈ Q → (j,b) ∈ Q → group i = group j → leaf a = leaf b →
    i = j ∧ a = b

def Single (Q : Finset (ι × ℕ)) (leaf : ℕ → ℕ) : Prop :=
  ∀ i a b, (i,a) ∈ Q → (i,b) ∈ Q → leaf a = leaf b → a = b

/-- The data at the actual marks. The target map and the leaf map are
both nondecreasing, so their fibers are intervals. -/
structure Ready (Q : Finset (ι × ℕ)) (group : ι → γ) (target leaf : ℕ → ℕ)
    (S : γ → Finset ℕ) : Prop where
  ordered : Monotone target
  sorted : Monotone leaf
  unique : UniqueLeaf Q group leaf
  same : One Q group target S
  apart : NoPair Q group target leaf S

variable {Q : Finset (ι × ℕ)} {group : ι → γ} {target leaf : ℕ → ℕ}
    {S : γ → Finset ℕ}

theorem uniqueLeaf_of_one (one : One Q group target S) (single : Single Q leaf)
    (sameLeaf : ∀ i j a b, (i,a) ∈ Q → (j,b) ∈ Q → group i = group j → a ≤ b →
      leaf a = leaf b → target a = target b ∧ Disjoint (Icc a b) (S (group i))) :
    UniqueLeaf Q group leaf := by
  have go : ∀ i j a b, (i,a) ∈ Q → (j,b) ∈ Q → group i = group j → a ≤ b →
      leaf a = leaf b → i = j ∧ a = b := by
    intro i j a b ha hb g ab e
    obtain ⟨eq,h⟩ := sameLeaf i j a b ha hb g ab e
    obtain rfl := one i j a b ha hb g ab eq h
    exact ⟨rfl,single _ _ _ ha hb e⟩
  intro i j a b ha hb g e
  rcases le_total a b with le | le
  · exact go i j a b ha hb g le e
  · obtain ⟨a,b⟩ := go j i b a hb ha g.symm le e.symm
    exact ⟨a.symm,b.symm⟩

end LargeTransversals.Upper.Cube.Bisect

end

section

/-!
# One charge at a dyadic division

Pair consecutive marks of a fixed group in a fixed target. If two such
pairs cross the middle of a dyadic node, their spans intersect. At a node
missing the cuts of both groups this gives precisely the forbidden test.
-/

namespace LargeTransversals.Upper.Cube.Bisect

open Finset Search.Split

variable {ι γ : Type*} {Q : Finset (ι × ℕ)} {group : ι → γ}
    {target leaf : ℕ → ℕ} {S : γ → Finset ℕ}
    {e f p q : ι × ℕ} {d h : ℕ}

/-- Last mark of a group in a target. -/
def Final (Q : Finset (ι × ℕ)) (group : ι → γ) (target : ℕ → ℕ) (e : ι × ℕ) : Prop :=
  ∀ p ∈ Q, group e.1 = group p.1 → target e.2 = target p.2 → p.2 ≤ e.2

/-- Consecutive marks crossing the two children of one dyadic node. -/
structure Branch (Q : Finset (ι × ℕ)) (group : ι → γ) (target leaf : ℕ → ℕ)
    (d : ℕ) (e p : ι × ℕ) : Prop where
  west : e ∈ Q
  east : p ∈ Q
  grp : group e.1 = group p.1
  tgt : target e.2 = target p.2
  lt : e.2 < p.2
  next : ∀ q ∈ Q, group e.1 = group q.1 → target e.2 = target q.2 →
    e.2 < q.2 → p.2 ≤ q.2
  node : sector d (leaf e.2) = sector d (leaf p.2)
  low : bit d (leaf e.2) = false
  high : bit d (leaf p.2) = true

def Clean (S : γ → Finset ℕ) (group : ι → γ) (leaf : ℕ → ℕ) (d : ℕ) (e : ι × ℕ) : Prop :=
  ∀ c ∈ S (group e.1), sector d (leaf e.2) ≠ sector d (leaf c)

theorem Ready.final_or_branch (r : Ready Q group target leaf S)
    (small : ∀ p ∈ Q, leaf p.2 < 2^h) (he : e ∈ Q) :
    Final Q group target e ∨ ∃ d < h, ∃ p, Branch Q group target leaf d e p := by
  classical
  by_cases last : Final Q group target e
  · exact Or.inl last
  right
  unfold Final at last
  push Not at last
  let R := Q.filter fun p => group e.1 = group p.1 ∧ target e.2 = target p.2 ∧ e.2 < p.2
  obtain ⟨w,hw,hg,ht,le⟩ := last
  obtain ⟨p,hp,minimal⟩ := R.exists_min_image Prod.snd
    ⟨w,mem_filter.mpr ⟨hw,hg,ht,le⟩⟩
  obtain ⟨mem,grp,tgt,lt⟩ := mem_filter.mp hp
  have diff : leaf e.2 ≠ leaf p.2 :=
    fun eq => lt.ne (r.unique _ _ _ _ he mem grp eq).2
  obtain ⟨d,hd,node,bits⟩ := split_exists (small _ he) (small _ mem) diff
  have east : bit d (leaf p.2) = true := by
    cases eq : bit d (leaf p.2)
    · rw [eq] at bits
      exact False.elim ((r.sorted lt.le).not_gt (before_of_bits node.symm eq bits))
    · rfl
  rw [east] at bits
  exact ⟨d,hd,p,he,mem,grp,tgt,lt,
    fun a ha g t later => minimal a (mem_filter.mpr ⟨ha,g,t,later⟩),node,bits,east⟩

namespace Branch

variable (a : Branch Q group target leaf d e p) (b : Branch Q group target leaf d f q)
    (same : sector d (leaf e.2) = sector d (leaf f.2))

include a b same

theorem across : max (leaf e.2) (leaf f.2) < min (leaf p.2) (leaf q.2) := by
  exact max_lt
    (lt_min (before_of_bits a.node a.low a.high)
      (before_of_bits (same.trans b.node) a.low b.high))
    (lt_min (before_of_bits (same.symm.trans a.node) b.low a.high)
      (before_of_bits b.node b.low b.high))

theorem overlap (mono : Monotone leaf) : e.2 < q.2 ∧ f.2 < p.2 := by
  have before := a.across b same
  have ex : leaf e.2 < leaf q.2 := (le_max_left _ _).trans_lt
    (before.trans_le (min_le_right _ _))
  have fx : leaf f.2 < leaf p.2 := (le_max_right _ _).trans_lt
    (before.trans_le (min_le_left _ _))
  exact ⟨lt_of_not_ge (fun le => ex.not_ge (mono le)),lt_of_not_ge (fun le => fx.not_ge (mono le))⟩

theorem common (mono : Monotone leaf) (ord : Monotone target) :
    target e.2 = target f.2 := by
  obtain ⟨ex,fx⟩ := a.overlap b same mono
  exact le_antisymm ((ord ex.le).trans_eq b.tgt.symm) ((ord fx.le).trans_eq a.tgt.symm)

/-- Uniqueness in a fixed group holds even at nodes crossing deletions. -/
theorem equal (r : Ready Q group target leaf S) (grp : group e.1 = group f.1) : e = f := by
  have tgt := a.common b same r.sorted r.ordered
  obtain ⟨ex,fx⟩ := a.overlap b same r.sorted
  have pos : e.2 = f.2 := le_antisymm
    (le_of_not_gt (fun le => ex.not_ge (b.next e a.west grp.symm tgt.symm le)))
    (le_of_not_gt (fun le => fx.not_ge (a.next f b.west grp tgt le)))
  exact Prod.ext (r.unique _ _ _ _ a.west b.west grp (congrArg leaf pos)).1 pos

theorem clear (mono : Monotone leaf) (clean : Clean S group leaf d e) :
    Disjoint (Icc (min e.2 f.2) (max p.2 q.2)) (S (group e.1)) := by
  refine disjoint_left.mpr ?_
  intro c hc sc
  obtain ⟨lc,cu⟩ := mem_Icc.mp hc
  apply clean c sc
  have lower : sector d (leaf e.2) ≤ sector d (leaf c) := by
    rcases min_le_iff.mp lc with le | le
    · exact sector_mono d (mono le)
    · exact same.le.trans (sector_mono d (mono le))
  have upper : sector d (leaf c) ≤ sector d (leaf e.2) := by
    rcases le_max_iff.mp cu with le | le
    · exact (sector_mono d (mono le)).trans_eq a.node.symm
    · exact (sector_mono d (mono le)).trans_eq (same.trans b.node).symm
  exact le_antisymm lower upper

/-- At a node that is clean for every charged pair, only one mark can
be charged across all groups. -/
theorem equal_of_clean (r : Ready Q group target leaf S)
    (ce : Clean S group leaf d e) (cf : Clean S group leaf d f) : e = f := by
  have dis₁ := a.clear b same r.sorted ce
  have dis₂ := b.clear a same.symm r.sorted cf
  rw [min_comm f.2, max_comm q.2] at dis₂
  have block := a.common b same r.sorted r.ordered
  have ee : e.1 = p.1 := r.same _ _ _ _ a.west a.east a.grp a.lt.le a.tgt
    (dis₁.mono_left (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
  have ff : f.1 = q.1 := r.same _ _ _ _ b.west b.east b.grp b.lt.le b.tgt
    (dis₂.mono_left (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
  apply a.equal b same r
  by_contra ne
  exact r.apart _ _ _ _ _ _ a.west (show (e.1,p.2) ∈ Q by rw [ee]; exact a.east)
    b.west (show (f.1,q.2) ∈ Q by rw [ff]; exact b.east) ne a.tgt block
      (block.trans b.tgt) (a.across b same) (disjoint_union_right.mpr ⟨dis₁,dis₂⟩)

end Branch
end LargeTransversals.Upper.Cube.Bisect

end

section

/-!
# The finite bisection estimate

At each depth one may charge clean branches to the left leaves, and
every other branch to an obstacle of its group in the dyadic node.
This loses at most one extra logarithm on the leaf term and does not
require a tree data structure or dense numbering of the leaves.
-/

namespace LargeTransversals.Upper.Cube.Bisect

open Finset Search.Split

variable {ι γ : Type*} {Q : Finset (ι × ℕ)} {group : ι → γ}
    {target leaf : ℕ → ℕ} {S : γ → Finset ℕ} {h d : ℕ}

theorem Ready.clean_le (r : Ready Q group target leaf S)
    {B : Finset (ι × ℕ)} (leaves : Finset ℕ) (hit : ∀ e ∈ Q, leaf e.2 ∈ leaves)
    (test : ∀ e ∈ B, (∃ p, Branch Q group target leaf d e p) ∧ Clean S group leaf d e) :
    B.card ≤ leaves.card := by
  refine card_le_card_of_injOn (fun e : ι × ℕ => leaf e.2) ?_ ?_
  · intro e he
    obtain ⟨_,b⟩ := (test e he).1
    exact hit e b.west
  · intro e he f hf eq
    obtain ⟨⟨_,a⟩,ca⟩ := test e he
    obtain ⟨⟨_,b⟩,cb⟩ := test f hf
    exact a.equal_of_clean b (congrArg (sector d) eq) r ca cb

variable [DecidableEq γ]

/-- Counting pairs rather than labels is essential in the terminal
application, since many labels of one group can claim one point on its cut. -/
theorem support_pairs {α : Type*} [DecidableEq α] (B : Finset (γ × α))
    (groups : Finset γ) (cut : γ → Finset α)
    (hit : ∀ e ∈ B, e.1 ∈ groups ∧ e.2 ∈ cut e.1) :
    B.card ≤ ∑ g ∈ groups, (cut g).card := by
  have sub : B ⊆ groups.biUnion (fun g => (cut g).image (fun b => (g,b))) := by
    intro e he
    exact mem_biUnion.mpr ⟨e.1,(hit e he).1,mem_image.mpr ⟨e.2,(hit e he).2,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

theorem Ready.dirty_le (r : Ready Q group target leaf S)
    {B : Finset (ι × ℕ)} (groups : Finset γ) (hit : ∀ e ∈ Q, group e.1 ∈ groups)
    (test : ∀ e ∈ B, (∃ p, Branch Q group target leaf d e p) ∧ ¬ Clean S group leaf d e) :
    B.card ≤ ∑ g ∈ groups, (S g).card := by
  let f (e : ι × ℕ) := (group e.1,sector d (leaf e.2))
  have inj : Set.InjOn f B := by
    intro e he a ha eq
    obtain ⟨_,p⟩ := (test _ he).1
    obtain ⟨_,q⟩ := (test _ ha).1
    exact p.equal q (congrArg Prod.snd eq) r (congrArg Prod.fst eq)
  let cut (g : γ) := (S g).image (fun c => sector d (leaf c))
  have covered : ∀ a ∈ B.image f, a.1 ∈ groups ∧ a.2 ∈ cut a.1 := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨_,p⟩,dirty⟩ := test _ he
    unfold Clean at dirty
    push Not at dirty
    obtain ⟨c,hc,eq⟩ := dirty
    exact ⟨hit _ p.west,mem_image.mpr ⟨c,hc,eq.symm⟩⟩
  rw [← card_image_of_injOn inj]
  exact (support_pairs _ groups cut covered).trans (sum_le_sum (fun _ _ => card_image_le))

theorem Ready.branch_le (r : Ready Q group target leaf S)
    {B : Finset (ι × ℕ)} (groups : Finset γ) (leaves : Finset ℕ)
    (hit : ∀ e ∈ Q, group e.1 ∈ groups ∧ leaf e.2 ∈ leaves)
    (test : ∀ e ∈ B, ∃ p, Branch Q group target leaf d e p) :
    B.card ≤ leaves.card + ∑ g ∈ groups, (S g).card := by
  classical
  rw [← card_filter_add_card_filter_not (s := B) (Clean S group leaf d)]
  exact Nat.add_le_add
    (r.clean_le leaves (fun e he => (hit e he).2)
      (fun _ h => ⟨test _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
    (r.dirty_le groups (fun e he => (hit e he).1)
      (fun _ h => ⟨test _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩))

omit [DecidableEq γ] in
theorem Ready.final_le (r : Ready Q group target leaf S)
    {B : Finset (ι × ℕ)} (groups : Finset γ) (targets : Finset ℕ)
    (hit : ∀ e ∈ Q, group e.1 ∈ groups ∧ target e.2 ∈ targets)
    (test : ∀ e ∈ B, e ∈ Q ∧ Final Q group target e) :
    B.card ≤ groups.card * targets.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun e : ι × ℕ => (group e.1,target e.2)) ?_ ?_
  · exact fun e he => mem_product.mpr (hit _ (test e he).1)
  · intro e he f hf eq
    obtain ⟨g,t⟩ := Prod.mk.inj eq
    obtain ⟨a,b⟩ := test _ he
    obtain ⟨c,d⟩ := test _ hf
    have same := le_antisymm (d e a g.symm t.symm) (b f c g t)
    exact Prod.ext (r.unique _ _ _ _ a c g (congrArg leaf same)).1 same

/-- Lemma 14.2 with explicit finite constants. A dyadic level is paid
once per occupied leaf and once per private obstacle, summed over groups. -/
theorem Ready.bound (r : Ready Q group target leaf S)
    (groups : Finset γ) (targets leaves : Finset ℕ)
    (used : ∀ p ∈ Q, group p.1 ∈ groups ∧ target p.2 ∈ targets ∧ leaf p.2 ∈ leaves)
    (small : ∀ p ∈ Q, leaf p.2 < 2^h) :
    Q.card ≤ groups.card * targets.card + h*(leaves.card + ∑ g ∈ groups, (S g).card) := by
  classical
  let last := Q.filter (Final Q group target)
  let atDepth (d : ℕ) := Q.filter fun e => ∃ p, Branch Q group target leaf d e p
  have sub : Q ⊆ last ∪ (range h).biUnion atDepth := by
    intro e he
    rcases r.final_or_branch small he with fin | ⟨d,lt,br⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he,fin⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨d,mem_range.mpr lt,mem_filter.mpr ⟨he,br⟩⟩)
  have tail : last.card ≤ groups.card * targets.card :=
    r.final_le groups targets
      (fun p hp => ⟨(used _ hp).1,(used _ hp).2.1⟩) (fun _ he => mem_filter.mp he)
  have step : ∀ d, (atDepth d).card ≤ leaves.card + ∑ g ∈ groups, (S g).card :=
    fun d => r.branch_le (d := d) groups leaves
      (fun p hp => ⟨(used _ hp).1,(used _ hp).2.2⟩) (fun _ he => (mem_filter.mp he).2)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add tail
    (card_biUnion_le.trans ((sum_le_sum (fun d _ => step d)).trans ?_))))
  simp

end LargeTransversals.Upper.Cube.Bisect

end

section

noncomputable section

/-!
# First occurrences in the common search

Choose one position of minimum time for every occupied label-slot pair.
The choice is made once. The local no-pair test need only apply to such
a choice, and the geometric input is just the ordered target and slot
structure on the marked path.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C} {Q : Finset (ℕ × ℕ)}
    {i x d g : ℕ}

/-- The chosen tag precedes or ties all tags of this label in this leaf. -/
def First (A : State C) (e : ℕ × ℕ) : Prop :=
  e ∈ A.points ∧ ∀ y ∈ A.tags e.1 (C.slot e.2), A.stamp e.2 ≤ A.stamp y

theorem First.label (h : First A (i,x)) : i ∈ C.labels := (State.mem_points.mp h.1).1
theorem First.tag (h : First A (i,x)) : x ∈ A.tags i (C.slot x) :=
  State.mem_tags.mpr ⟨(State.mem_points.mp h.1).2,rfl⟩
theorem First.bound (h : First A (i,x)) : x ≤ t.p.length :=
  (State.mem_coords.mp (State.mem_points.mp h.1).2).1

/-- Ties do not add a multiplicity to the bisection estimate. -/
theorem firsts (A : State C) :
    ∃ Q : Finset (ℕ × ℕ), (∀ e ∈ Q, First A e) ∧ Single Q C.slot ∧ A.slots.card = Q.card := by
  have pick : ∀ p ∈ A.slots, ∃ e : ℕ × ℕ, First A e ∧ (e.1,C.slot e.2) = p := by
    rintro ⟨i,s⟩ hp
    obtain ⟨hi,nonempty⟩ := State.mem_slots.mp hp
    obtain ⟨x,hx,first⟩ := (A.tags i s).exists_min_image A.stamp nonempty
    obtain ⟨hc,eq⟩ := State.mem_tags.mp hx
    subst s
    exact ⟨(i,x),⟨State.mem_points.mpr ⟨hi,hc⟩,first⟩,rfl⟩
  choose! rep spec using pick
  let f := fun e : ℕ × ℕ => (e.1,C.slot e.2)
  have back : ∀ p ∈ A.slots, f (rep p) = p := fun p h => (spec p h).2
  have left : ∀ e ∈ A.slots.image rep, rep (f e) = e := by
    intro e h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [back p hp]
  refine ⟨A.slots.image rep,?_,?_,?_⟩
  · intro e h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (spec _ hp).1
  · intro i x y hx hy eq
    have same : f (i,x) = f (i,y) := Prod.ext rfl eq
    exact congrArg Prod.snd ((left _ hx).symm.trans ((congrArg rep same).trans (left _ hy)))
  · refine (card_image_of_injOn ?_).symm
    intro p hp q hq e
    exact (back _ hp).symm.trans ((congrArg f e).trans (back _ hq))

variable {γ : Type*} {group : ℕ → γ} {target : ℕ → ℕ} {S : γ → Finset ℕ}

/-- In the simultaneous search the no-pair test is needed only on four
first deliveries in strictly separated leaves of one target. -/
def NoFirstPair (A : State C) (group : ℕ → γ) (target : ℕ → ℕ)
    (S : γ → Finset ℕ) : Prop :=
  ∀ i j a b x y, First A (i,a) → First A (i,b) → First A (j,x) → First A (j,y) →
    group i ≠ group j → target a = target b → target a = target x → target a = target y →
    max (C.slot a) (C.slot x) < min (C.slot b) (C.slot y) →
    Disjoint (Icc (min a x) (max b y)) (S (group i) ∪ S (group j)) → False

theorem slots_le (groups : Finset γ)
    (labels : ∀ i ∈ C.labels, group i ∈ groups)
    (ord : Monotone target) (mono : Monotone C.slot)
    (same : One A.points group target S)
    (leaf : ∀ i j a b, (i,a) ∈ A.points → (j,b) ∈ A.points →
      group i = group j → a ≤ b → C.slot a = C.slot b →
      target a = target b ∧ Disjoint (Icc a b) (S (group i)))
    (no : NoFirstPair A group target S) (depth : ∀ e ∈ A.points, C.slot e.2 < 2^d) :
    A.slots.card ≤ groups.card * ((Iic t.p.length).image target).card +
      d*(((Iic t.p.length).image C.slot).card + ∑ g ∈ groups, (S g).card) := by
  classical
  obtain ⟨Q,hQ,single,eq⟩ := firsts A
  have mem : ∀ e ∈ Q, e ∈ A.points := fun e he => (hQ e he).1
  have one : One Q group target S := fun _ _ _ _ a b => same _ _ _ _ (mem _ a) (mem _ b)
  have ready : Ready Q group target C.slot S := by
    refine ⟨ord,mono,uniqueLeaf_of_one one single ?_,one,?_⟩
    · exact fun _ _ _ _ a b => leaf _ _ _ _ (mem _ a) (mem _ b)
    · exact fun _ _ _ _ _ _ a b x y => no _ _ _ _ _ _
        (hQ _ a) (hQ _ b) (hQ _ x) (hQ _ y)
  rw [eq]
  apply ready.bound groups _ _ _ (fun e h => depth _ (mem e h))
  rintro ⟨i,x⟩ h
  have he := hQ _ h
  exact ⟨labels _ he.label,mem_image_of_mem _ (mem_Iic.mpr he.bound),
    mem_image_of_mem _ (mem_Iic.mpr he.bound)⟩

/-- The wide target grid and the more finely cut common grid. The latter
uses stationary singleton blocks for the union of the individual cuts. -/
theorem refined_slots_le (groups : Finset γ) (fixed extra : Finset ℕ)
    (labels : ∀ i ∈ C.labels, group i ∈ groups)
    (tgt : target = Grid.refined t.p.length g fixed)
    (refineSlot : C.slot = Grid.refined t.p.length g (fixed ∪ extra))
    (covers : ∀ b ∈ groups, S b ⊆ extra)
    (free : ∀ e ∈ A.points, e.2 ∉ extra)
    (same : One A.points group target S) (no : NoFirstPair A group target S)
    (depth : t.p.length < 2^d) :
    A.slots.card ≤ groups.card * (2*(t.p.length/g)+1+2*fixed.card) +
      d*(2*(t.p.length/g)+1+2*(fixed.card+extra.card) + ∑ b ∈ groups, (S b).card) := by
  have mono : Monotone C.slot := refineSlot.symm ▸ Grid.refined_mono _ _ _
  have ord : Monotone target := tgt.symm ▸ Grid.refined_mono _ _ _
  have leaf : ∀ i j a b, (i,a) ∈ A.points → (j,b) ∈ A.points →
      group i = group j → a ≤ b → C.slot a = C.slot b →
      target a = target b ∧ Disjoint (Icc a b) (S (group i)) := by
    intro i j a b ha _ _ ab eq
    rw [refineSlot] at eq
    rcases ab.eq_or_lt with e | lt
    · subst b
      refine ⟨rfl,disjoint_left.mpr ?_⟩
      intro c mc cut
      obtain ⟨ac,ca⟩ := mem_Icc.mp mc
      exact free _ ha (covers _ (labels _ (State.mem_points.mp ha).1)
        ((le_antisymm ca ac) ▸ cut))
    have clear : ∀ c ∈ fixed ∪ extra, a ≤ c → c ≤ b → False :=
      fun _ hc l r => Grid.refined_clear eq lt l r hc
    rw [tgt]
    exact ⟨Grid.refined_same ab (Grid.refined_parts eq).1
      (fun c hc => clear c (mem_union_left _ hc)), disjoint_left.mpr
      (fun _ h mem => clear _ (mem_union_right _
        (covers _ (labels _ (State.mem_points.mp ha).1) mem)) (mem_Icc.mp h).1 (mem_Icc.mp h).2)⟩
  have hsmall : ∀ e ∈ A.points, C.slot e.2 < 2^d := by
    rintro ⟨i,x⟩ h
    rw [refineSlot]
    exact (Grid.refined_le _ _ _ x).trans_lt
      (((State.mem_coords.mp (State.mem_points.mp h).2).1).trans_lt depth)
  have h := slots_le groups labels ord mono same leaf no hsmall
  rw [tgt,refineSlot] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Grid.refined_total _ _ _))
    (Nat.mul_le_mul_left d (Nat.add_le_add_right
      ((Grid.refined_total _ _ _).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (card_union_le _ _)) _)) _)))

end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# Reducing incidences to a small set of terminal-group pairs

Use singleton leaves for the terminals. All incidences outside the
corresponding group's cut can be paid privately by bisection. For the
other incidences only the number of terminal-group pairs is bounded.
The subsequent terminal selection controls their full multiplicity.
-/

namespace LargeTransversals.Upper.Cube.Bisect

open Finset

variable {ι γ : Type*} {Q R : Finset (ι × ℕ)} {group : ι → γ} {target leaf : ℕ → ℕ}
    {S : γ → Finset ℕ} {h : ℕ}

theorem One.mono (one : One Q group target S) (sub : R ⊆ Q) :
    One R group target S :=
  fun _ _ _ _ a b => one _ _ _ _ (sub a) (sub b)

theorem NoPair.mono (no : NoPair Q group target leaf S) (sub : R ⊆ Q) :
    NoPair R group target leaf S :=
  fun _ _ _ _ _ _ a b c d => no _ _ _ _ _ _ (sub a) (sub b) (sub c) (sub d)

theorem Ready.mono (r : Ready Q group target leaf S) (sub : R ⊆ Q) :
    Ready R group target leaf S where
  ordered := r.ordered
  sorted := r.sorted
  unique _ _ _ _ a b := r.unique _ _ _ _ (sub a) (sub b)
  same := r.same.mono sub
  apart := r.apart.mono sub

theorem terminal_ready (ord : Monotone target)
    (outside : ∀ e ∈ Q, e.2 ∉ S (group e.1)) (one : One Q group target S)
    (no : NoPair Q group target id S) : Ready Q group target id S := by
  refine ⟨ord,monotone_id,uniqueLeaf_of_one one (fun _ _ _ _ _ e => e) ?_,one,no⟩
  intro i j a b ha _ _ _ eq
  change a = b at eq
  subst b
  refine ⟨rfl,disjoint_left.mpr ?_⟩
  intro c hc cut
  obtain ⟨ac,ca⟩ := mem_Icc.mp hc
  exact outside (i,a) ha ((le_antisymm ca ac) ▸ cut)

section Group

variable [DecidableEq γ]

theorem outside_bound (groups : Finset γ) (targets points : Finset ℕ)
    (ord : Monotone target) (outside : ∀ e ∈ Q, e.2 ∉ S (group e.1))
    (one : One Q group target S) (no : NoPair Q group target id S)
    (used : ∀ e ∈ Q, group e.1 ∈ groups ∧ target e.2 ∈ targets ∧ e.2 ∈ points)
    (small : ∀ e ∈ Q, e.2 < 2^h) :
    Q.card ≤ groups.card * targets.card + h*(points.card + ∑ g ∈ groups, (S g).card) :=
  (terminal_ready ord outside one no).bound groups targets points used small

end Group

section Nat

open Terminal

variable {E : Table} {g : ℕ → ℕ} {cut : ℕ → Finset ℕ}

/-- Retain only the incidences where the terminal belongs to the
supplying group's own cut. -/
def onCut (E : Table) (g : ℕ → ℕ) (cut : ℕ → Finset ℕ) : Table :=
  E.filter (fun e => e.2 ∈ cut (g e.1))

theorem mem_onCut {e : ℕ × ℕ} :
    e ∈ onCut E g cut ↔ e ∈ E ∧ e.2 ∈ cut (g e.1) := mem_filter

theorem onCut_sub (E : Table) (g : ℕ → ℕ) (cut : ℕ → Finset ℕ) :
    onCut E g cut ⊆ E := filter_subset _ _

theorem cells_onCut (groups : Finset ℕ) (hit : ∀ e ∈ E, g e.1 ∈ groups) :
    (cells (onCut E g cut) g).card ≤ ∑ a ∈ groups, (cut a).card := by
  apply support_pairs _ groups cut
  intro p hp
  obtain ⟨e,h,rfl⟩ := mem_image.mp hp
  exact ⟨hit e (mem_onCut.mp h).1,(mem_onCut.mp h).2⟩

theorem removed (groups : Finset ℕ) (hit : ∀ e ∈ E, g e.1 ∈ groups)
    (ord : Monotone target) (one : One E g target cut) (no : NoPair E g target id cut)
    (small : ∀ e ∈ E, e.2 < 2^h) :
    (E \ onCut E g cut).card ≤ groups.card * (targets E target).card +
      h*((points E).card + ∑ a ∈ groups, (cut a).card) := by
  have sub : E \ onCut E g cut ⊆ E := sdiff_subset
  refine outside_bound groups _ _ ord ?_ (one.mono sub) (no.mono sub) ?_
    (fun e he => small e (sub he))
  · intro e he inCut
    exact (mem_sdiff.mp he).2 (mem_onCut.mpr ⟨sub he,inCut⟩)
  · intro e he
    have m : e.2 ∈ points E := mem_image_of_mem _ (sub he)
    exact ⟨hit e (sub he),mem_image_of_mem _ m,m⟩

theorem terminal_partition (groups : Finset ℕ) (hit : ∀ e ∈ E, g e.1 ∈ groups)
    (ord : Monotone target) (one : One E g target cut) (no : NoPair E g target id cut)
    (small : ∀ e ∈ E, e.2 < 2^h) :
    ∃ E' ⊆ E, (cells E' g).card ≤ ∑ a ∈ groups, (cut a).card ∧
      (E \ E').card ≤ groups.card * (targets E target).card +
        h*((points E).card + ∑ a ∈ groups, (cut a).card) :=
  ⟨onCut E g cut,onCut_sub _ _ _,cells_onCut groups hit,
    removed groups hit ord one no small⟩

/-- Purely numerical version, using the common budgets for targets
and cuts. This also allows extra cuts from the simultaneous search. -/
theorem terminal_cost {s N D U : ℕ}
    (groups : Finset ℕ) (hit : ∀ e ∈ E, g e.1 ∈ groups)
    (ord : Monotone target) (one : One E g target cut) (no : NoPair E g target id cut)
    (small : ∀ e ∈ E, e.2 < 2^h) (gn : groups.card ≤ s)
    (tn : (targets E target).card ≤ N) (pn : (points E).card ≤ U)
    (charge : ∑ a ∈ groups, (cut a).card ≤ D) :
    (cells (onCut E g cut) g).card ≤ D ∧
    (E \ onCut E g cut).card ≤ s * N + h*(U+D) :=
  ⟨(cells_onCut groups hit).trans charge,
   (removed groups hit ord one no small).trans (Nat.add_le_add (Nat.mul_le_mul gn tn)
     (Nat.mul_le_mul_left h (Nat.add_le_add pn charge)))⟩

end Nat
end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# Projecting the individual cuts and using their separation

The common protection is not paid for once per group. For a marked target
it suffices that the relevant interval misses this protection. Only the
additional group cuts are projected to positions and counted.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P H : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C}
    {ι γ : Type*} {group : ι → γ} {labels : Finset ι} {I : ι → Finset V}
    {cut : γ → Finset V} {Q : Finset (ι × ℕ)} {target : ℕ → ℕ}
    {v : V} {x b : ℕ} {g : γ}

/-- Projection of a group cut, ignoring the vertices off the track. -/
def proj (t : Track G P σ) (cut : γ → Finset V) (a : γ) : Finset ℕ :=
  (cut a ∩ P).image t.idx

theorem mem_proj :
    x ∈ proj t cut g ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ cut g := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨k,p⟩ := mem_inter.mp hw
    exact ⟨t.idx_le p,by rwa [t.getVert_idx p]⟩
  · rintro ⟨hx,h⟩
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨h,t.mem _⟩,t.idx_getVert hx⟩

theorem proj_card (t : Track G P σ) (cut : γ → Finset V) (g : γ) :
    (proj t cut g).card ≤ (cut g).card :=
  card_image_le.trans (card_le_card inter_subset_left)

theorem sum_proj (t : Track G P σ) (cut : γ → Finset V) (groups : Finset γ) :
    ∑ g ∈ groups, (proj t cut g).card ≤ ∑ g ∈ groups, (cut g).card :=
  sum_le_sum (fun _ _ => proj_card _ _ _)

theorem proj_disjoint {l r : ℕ} (rb : r ≤ t.p.length) :
    Disjoint (Icc l r) (proj t cut g) ↔ Disjoint (t.span l r) (cut g) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro w hw m
    obtain ⟨a,la,ar,rfl⟩ := t.mem_span.mp hw
    exact Finset.disjoint_left.mp h (mem_Icc.mpr ⟨la,ar⟩) (mem_proj.mpr ⟨ar.trans rb,m⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro a ha m
    exact Finset.disjoint_left.mp h (mem_image_of_mem t.p.getVert ha) (mem_proj.mp m).2

/-- Separation delivered by the individual searches. -/
def Separates (G : SimpleGraph V) (labels : Finset ι) (group : ι → γ)
    (I : ι → Finset V) (H : Finset V) (cut : γ → Finset V) : Prop :=
  ∀ i ∈ labels, ∀ j ∈ labels, group i = group j →
    ∀ u ∈ I i, ∀ v ∈ I j, ∀ p : G.Walk u v,
      Disjoint p.support.toFinset (H ∪ cut (group i)) → i = j

/-- Used for terminal contacts as well as accepted tags. A contact may
lie on the group's cut. We ask for a surviving path only when it does not. -/
def Accessible (t : Track G P σ) (Q : Finset (ι × ℕ)) (labels : Finset ι)
    (group : ι → γ) (I : ι → Finset V) (H : Finset V) (cut : γ → Finset V) : Prop :=
  ∀ i x, (i,x) ∈ Q → i ∈ labels ∧ x ≤ t.p.length ∧
    (t.p.getVert x ∉ cut (group i) →
      ∃ u ∈ I i, ∃ p : G.Walk u (t.p.getVert x), Disjoint p.support.toFinset (H ∪ cut (group i)))

theorem Separates.one (sep : Separates G labels group I H cut)
    (hit : Accessible t Q labels group I H cut)
    (clear : ∀ i a b, (i,a) ∈ Q → b ≤ t.p.length → a ≤ b → target a = target b →
      Disjoint (t.span a b) H) :
    One Q group target (proj t cut) := by
  intro i j a b ha hb grp ab eq clean
  obtain ⟨hi,le₁,p⟩ := hit i a ha
  obtain ⟨hj,le₂,q⟩ := hit j b hb
  have mid := (proj_disjoint le₂).mp clean
  have left : t.p.getVert a ∉ cut (group i) :=
    Finset.disjoint_left.mp mid (t.mem_span.mpr ⟨a,le_rfl,ab,rfl⟩)
  have right : t.p.getVert b ∉ cut (group j) := by
    rw [← grp]
    exact Finset.disjoint_left.mp mid (t.mem_span.mpr ⟨b,ab,le_rfl,rfl⟩)
  obtain ⟨u,hu,p,hp⟩ := p left
  obtain ⟨v,hv,q,hq⟩ := q right
  rw [← grp] at hq
  apply sep _ hi _ hj grp u hu v hv ((p.append (walkSlice t.p ab)).append q.reverse)
  rw [vertices_append,vertices_reverse,vertices_append,walkSlice_verts t.p ab le₂]
  exact disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hp,disjoint_union_right.mpr ⟨clear _ _ _ ha le₂ ab eq,mid⟩⟩,hq⟩

/-- The predecessor of a record supplies a genuine walk back to an
issuing point of the same label. Every vertex is owned by that label. -/
theorem path_to_record (rec : A.Recorded) (hv : v ∈ A.owned) :
    ∃ u ∈ C.I (A.owner v), ∃ p : G.Walk u v,
      ∀ w ∈ p.support.toFinset, w ∈ A.owned ∧ A.owner w = A.owner v := by
  suffices aux : ∀ n, ∀ v ∈ A.owned, A.time v ≤ n →
      ∃ u ∈ C.I (A.owner v), ∃ p : G.Walk u v,
        ∀ w ∈ p.support.toFinset, w ∈ A.owned ∧ A.owner w = A.owner v from
    aux _ _ hv le_rfl
  intro n
  induction n with
  | zero =>
    intro u own bd
    have start : u ∈ C.starts := by
      by_contra bad
      have := rec.pred_lt own bad
      omega
    refine ⟨u,(rec.source own start).1,.nil,?_⟩
    intro w hw
    have e : w = u := List.mem_singleton.mp (List.mem_toFinset.mp hw)
    subst w
    exact ⟨own,rfl⟩
  | succ n ih =>
    intro u own bd
    by_cases start : u ∈ C.starts
    · refine ⟨u,(rec.source own start).1,.nil,?_⟩
      intro w hw
      have e : w = u := List.mem_singleton.mp (List.mem_toFinset.mp hw)
      exact e.symm ▸ (show u ∈ A.owned ∧ A.owner u = A.owner u from ⟨own,rfl⟩)
    obtain ⟨prev,eq,adj,_⟩ := rec.pred u own start
    have low := rec.pred_lt own start
    obtain ⟨z,hz,p,hp⟩ := ih _ prev (by omega)
    rw [eq] at hz hp
    refine ⟨z,hz,p.append (.cons adj .nil),?_⟩
    intro w hw
    rw [vertices_append] at hw
    rcases mem_union.mp hw with inP | after
    · exact hp w inP
    rcases List.mem_cons.mp (List.mem_toFinset.mp after) with e | e
    · subst w
      exact ⟨prev,eq⟩
    · have h : w = u := List.mem_singleton.mp e
      subst w
      exact ⟨own,rfl⟩

theorem accessible_points {group : ℕ → γ} (rec : A.Recorded)
    (covered : ∀ i ∈ C.labels, H ∪ cut (group i) ⊆ C.stop ∪ C.D) :
    Accessible t A.points C.labels group C.I H cut := by
  intro i x h
  obtain ⟨hi,hx⟩ := State.mem_points.mp h
  obtain ⟨le,own,_,eq⟩ := State.mem_coords.mp hx
  refine ⟨hi,le,?_⟩
  intro _
  obtain ⟨u,hu,p,hp⟩ := path_to_record rec own
  rw [eq] at hu
  refine ⟨u,hu,p,Finset.disjoint_left.mpr ?_⟩
  intro w hw hit
  obtain ⟨_,stop,free,_⟩ := rec.valid w (hp w hw).1
  exact (mem_union.mp (covered i hi hit)).elim stop free.1

end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# Paying for discarded incidences in the individual deletion sets

Off the track a reached cut point can have at most one supplier per
group. Among groups whose own cut misses the point there is at most
one supplying group. This pays for all temporary exterior cuts while
retaining a common set consisting of track points.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset

variable {ι γ α V : Type*} [DecidableEq ι] [DecidableEq V]
    {Q : Finset (ι × V)} {labels : Finset ι} {group : ι → γ} {cut : γ → Finset V}
    {sites : Finset V} {W : ι → Finset V}

/-- Add the points corresponding to the listed incidences at each label. -/
def pay (W : ι → Finset V) (E : Finset (ι × α)) (point : α → V) (i : ι) : Finset V :=
  W i ∪ (E.filter (fun e => e.1 = i)).image (fun e => point e.2)

theorem mem_pay {point : α → V} {E : Finset (ι × α)} {i : ι} {v : V} :
    v ∈ pay W E point i ↔ v ∈ W i ∨ ∃ x, (i,x) ∈ E ∧ point x = v := by
  rw [pay,mem_union]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨j,x⟩,hx,e⟩ := mem_image.mp h
    obtain ⟨hm,hj⟩ := mem_filter.mp hx
    have hji : j = i := hj
    exact ⟨x,hji ▸ hm,e⟩
  · rintro ⟨x,hx,e⟩
    exact mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨hx,rfl⟩,e⟩

theorem pay_le (labels : Finset ι) (W : ι → Finset V)
    (E : Finset (ι × α)) (point : α → V) :
    ∑ i ∈ labels, (pay W E point i).card ≤ (∑ i ∈ labels, (W i).card) + E.card := by
  have each : ∀ i, (pay W E point i).card ≤ (W i).card +
      (E.filter (fun e => e.1 = i)).card :=
    fun i => (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter]
  exact Nat.add_le_add_left (card_filter_le _ _) _

omit [DecidableEq ι] in
theorem window_le (labels : Finset ι) (windows : ι → Finset V) (sites : Finset V)
    (apart : ∀ i ∈ labels, ∀ j ∈ labels, ∀ v ∈ windows i, v ∈ windows j → i = j) :
    ∑ i ∈ labels, (windows i ∩ sites).card ≤ sites.card := by
  have dis : (labels : Set ι).PairwiseDisjoint (fun i => windows i ∩ sites) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ a b =>
      ne (apart i hi j hj _ (mem_inter.mp a).1 (mem_inter.mp b).1)
  rw [← card_biUnion dis]
  apply card_le_card
  intro v hv
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
  exact (mem_inter.mp h).2

omit [DecidableEq ι] in
/-- Private cost of off-track points of the new separator. No ordering
of these points is required. -/
theorem exterior_le (groups : Finset γ) (sites : Finset V)
    (hit : ∀ p ∈ Q, group p.1 ∈ groups ∧ p.2 ∈ sites)
    (same : ∀ i j v, (i,v) ∈ Q → (j,v) ∈ Q → group i = group j → i = j)
    (cross : ∀ i j v, (i,v) ∈ Q → (j,v) ∈ Q →
      v ∉ cut (group i) → v ∉ cut (group j) → group i = group j) :
    Q.card ≤ (∑ g ∈ groups, (cut g).card) + sites.card := by
  classical
  let test := fun e : ι × V => e.2 ∈ cut (group e.1)
  let f := fun e : ι × V => (group e.1,e.2)
  have inj : Set.InjOn f Q := by
    rintro ⟨i,v⟩ hi ⟨j,w⟩ hj eq
    obtain ⟨g,e⟩ := Prod.mk.inj eq
    change v = w at e
    subst w
    exact Prod.ext (same _ _ _ hi hj g) rfl
  have a : (Q.filter test).card ≤ ∑ g ∈ groups, (cut g).card := by
    rw [← card_image_of_injOn (inj.mono (filter_subset test Q))]
    apply support_pairs _ groups cut
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact ⟨(hit _ (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  have b : (Q.filter (fun e => ¬test e)).card ≤ sites.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => (hit _ (mem_filter.mp h).1).2
    · rintro ⟨i,v⟩ hi ⟨j,w⟩ hj e
      change v = w at e
      subst w
      obtain ⟨hi,ci⟩ := mem_filter.mp hi
      obtain ⟨hj,cj⟩ := mem_filter.mp hj
      exact Prod.ext (same _ _ _ hi hj (cross _ _ _ hi hj ci cj)) rfl
  rw [← card_filter_add_card_filter_not (s := Q) test]
  exact Nat.add_le_add a b

theorem exterior_pay (groups : Finset γ) (labels : Finset ι) (sites : Finset V)
    (W : ι → Finset V)
    (hit : ∀ p ∈ Q, group p.1 ∈ groups ∧ p.2 ∈ sites)
    (same : ∀ i j v, (i,v) ∈ Q → (j,v) ∈ Q → group i = group j → i = j)
    (cross : ∀ i j v, (i,v) ∈ Q → (j,v) ∈ Q →
      v ∉ cut (group i) → v ∉ cut (group j) → group i = group j) :
    ∑ i ∈ labels, (pay W Q id i).card ≤
      (∑ i ∈ labels, (W i).card) + ((∑ g ∈ groups, (cut g).card) + sites.card) :=
  (pay_le labels W Q id).trans
    (Nat.add_le_add_left (exterior_le groups sites hit same cross) _)

end LargeTransversals.Upper.Cube.Bisect

end

end

section

noncomputable section

/-!
# The common frontier after the individual cuts

Use the ordinary target grid, refined only at track vertices of individual
cuts, for the simultaneous search. The old common protection must be
constant on a target. All private obstacles are paid in the total sum of
cut sizes, including cuts off the track.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset SimpleGraph Search Grow

variable {V γ : Type*} [DecidableEq V] {G : SimpleGraph V} {P H : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C} {cut : γ → Finset V}
    {group : ℕ → γ} {groups fixed extra : Finset ℕ} {T : Finset γ}
    {target : ℕ → ℕ} {depth g n s f X : ℕ}

def receivers (n g f : ℕ) : ℕ := 2*(n/g)+1+2*f

def lists (n g depth s f X : ℕ) : ℕ :=
  s*receivers n g f + depth*(receivers n g f + 3*X)

def amount (n g depth s f X : ℕ) : ℕ :=
  2*lists n g depth s f X + ((Nat.log 2 n + 1)*(4*n)+n)/g

/-- No assumption about the number of tags or already separated regions. -/
structure Common (C : Config t) (group : ℕ → γ) (T : Finset γ)
    (H : Finset V) (cut : γ → Finset V) (fixed extra : Finset ℕ)
    (target : ℕ → ℕ) (g : ℕ) : Prop where
  labels : ∀ i ∈ C.labels, group i ∈ T
  tgt : target = Grid.refined t.p.length g fixed
  leaf : C.slot = Grid.refined t.p.length g (fixed ∪ extra)
  horizon : C.T = g
  positive : 0 < g
  covers : ∀ a ∈ T, proj t cut a ⊆ extra
  stop : ∀ x ∈ extra, x ≤ t.p.length → t.p.getVert x ∈ C.stop
  base : H ⊆ C.stop ∪ C.D
  stable : ∀ x y, x ≤ t.p.length → y ≤ t.p.length → target x = target y →
    t.p.getVert x ∈ H → t.p.getVert y ∈ H
  obstacles : ∀ a ∈ T, cut a ⊆ C.stop ∪ C.D
  separate : Separates G C.labels group C.I H cut

theorem total_extra (t : Track G P σ) (cut : γ → Finset V) (T : Finset γ) :
    (T.biUnion (proj t cut)).card ≤ ∑ a ∈ T, (cut a).card :=
  card_biUnion_le.trans (sum_proj _ _ _)

namespace Common

variable (c : Common C group T H cut fixed extra target g)
include c

theorem one (rec : A.Recorded) : One A.points group target (proj t cut) := by
  apply c.separate.one (accessible_points rec
    (fun i hi => union_subset c.base (c.obstacles _ (c.labels _ hi))))
  intro i a b ha hb _ eq
  obtain ⟨le,own,_,_⟩ := State.mem_coords.mp (State.mem_points.mp ha).2
  obtain ⟨_,ns,free,_⟩ := rec.valid _ own
  have ord : Monotone target := c.tgt.symm ▸ Grid.refined_mono _ _ _
  apply Finset.disjoint_left.mpr
  intro w hw hit
  obtain ⟨x,ax,xb,rfl⟩ := t.mem_span.mp hw
  have same : target x = target a := le_antisymm
    ((ord xb).trans_eq eq.symm) (ord ax)
  exact (mem_union.mp (c.base (c.stable _ _ (xb.trans hb) le same hit))).elim ns free.1

theorem free (rec : A.Recorded) : ∀ e ∈ A.points, e.2 ∉ extra := by
  rintro ⟨i,x⟩ h hit
  obtain ⟨le,own,_,_⟩ := State.mem_coords.mp (State.mem_points.mp h).2
  exact (rec.valid _ own).2.1 (c.stop x hit le)

theorem list_bound (rec : A.Recorded) (no : NoFirstPair A group target (proj t cut))
    (space : t.p.length ≤ n) (height : t.p.length < 2^depth)
    (num : T.card ≤ s) (stat : fixed.card ≤ f)
    (union : extra.card ≤ X) (sum : ∑ a ∈ T, (cut a).card ≤ X) :
    A.slots.card ≤ lists n g depth s f X := by
  have b := refined_slots_le T fixed extra c.labels c.tgt c.leaf c.covers
    (c.free rec) (c.one rec) no height
  have grid := Nat.div_le_div_right (c := g) space
  have pay := (sum_proj t cut T).trans sum
  refine b.trans (Nat.add_le_add (Nat.mul_le_mul num ?_) (Nat.mul_le_mul_left depth ?_))
  · unfold receivers
    omega
  · unfold receivers
    omega

/-- The new simultaneous cut can be chosen disjoint from every issuing
interval, including stopped points in that interval. -/
theorem boundary (rec : A.Recorded) (no : NoFirstPair A group target (proj t cut))
    (space : t.p.length ≤ n) (size : A.owned.card ≤ n) (height : t.p.length < 2^depth)
    (num : T.card ≤ s) (stat : fixed.card ≤ f)
    (union : extra.card ≤ X) (sum : ∑ a ∈ T, (cut a).card ≤ X) :
    ∃ d < g, (Count.boundary A d).card ≤ amount n g depth s f X ∧
      Disjoint (Count.boundary A d) (C.stop ∪ C.D) ∧
      ∀ i ∈ C.labels, Disjoint (Count.boundary A d) (C.I i) := by
  obtain ⟨d,hd,bd⟩ := Frontier.slice rec (c.horizon.symm ▸ c.positive) space size
  rw [c.horizon] at hd bd
  exact ⟨d,hd,bd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (c.list_bound rec no space height num stat union sum)) _),
    Frontier.fresh rec,fun _ hi => Frontier.keeps rec hi⟩

end Common
end LargeTransversals.Upper.Cube.Bisect

end

end

section

/-!
# Bounded matchings at a fixed depth

A label crosses a dyadic node if two of its marks, in a single target,
lie in the opposite children. At one depth the distinct nodes are
disjoint intervals of the rail. Exterior applications use actual
vertices as sites and do not require a track order.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Finset Search.Split

def Cross (E : Finset (ℕ × ℕ)) (target : ℕ → ℕ) (d j i : ℕ) : Prop :=
  ∃ x y, (i,x) ∈ E ∧ (i,y) ∈ E ∧ target x = target y ∧
    sector d x = j ∧ sector d y = j ∧ bit d x = false ∧ bit d y = true

/-- Fixed groups, with distinct sites, distinct labels on the left
and distinct labels on the right. -/
def NoMatching {α : Type*} (R : α → ℕ → Prop) (group : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ a b, a ≠ b → ∀ (x : Fin r → α) (i j : Fin r → ℕ),
    Function.Injective x → Function.Injective i → Function.Injective j →
      (∀ k, R (x k) (i k) ∧ R (x k) (j k) ∧ group (i k) = a ∧ group (j k) = b) → False

structure Controlled {α : Type*} (R : α → ℕ → Prop) (group : ℕ → ℕ) (r : ℕ) : Prop where
  same : ∀ x i j, R x i → R x j → group i = group j → i = j
  small : NoMatching R group r

variable {α : Type*} {R R' : α → ℕ → Prop} {group : ℕ → ℕ} {r : ℕ}
    {E F : Finset (ℕ × ℕ)} {target : ℕ → ℕ} {d j i : ℕ}

theorem Controlled.mono (c : Controlled R group r) (sub : ∀ x i, R' x i → R x i) :
    Controlled R' group r where
  same x i j hi hj g := c.same x i j (sub _ _ hi) (sub _ _ hj) g
  small a b ne x i j hx hi hj cert := c.small a b ne x i j hx hi hj fun k =>
    ⟨sub _ _ (cert k).1,sub _ _ (cert k).2.1,(cert k).2.2⟩

theorem Cross.mono (e : Cross E target d j i) (sub : E ⊆ F) : Cross F target d j i := by
  obtain ⟨x,y,hx,hy,other⟩ := e
  exact ⟨x,y,sub hx,sub hy,other⟩

theorem Cross.positions (e : Cross E target d j i) :
    ∃ x y, (i,x) ∈ E ∧ (i,y) ∈ E ∧ target x = target y ∧ x < y ∧
      sector d x = j ∧ sector d y = j ∧ bit d x = false ∧ bit d y = true := by
  obtain ⟨x,y,hx,hy,t,a,b,l,h⟩ := e
  exact ⟨x,y,hx,hy,t,before_of_bits (a.trans b.symm) l h,a,b,l,h⟩

end LargeTransversals.Upper.Cube.Bisect

end

section

noncomputable section

/-!
# Uniform size of the simultaneous separator

The number of previous groups is charged once per target. The additional
stationary sites in the refined slots enter only through the total sizes
of the cuts. The same threshold works for every allowed loss exponent.
-/

namespace LargeTransversals.Upper.Cube.Bisect
open Filter Search Real

variable {ξ δ : ℝ} {C k n g s f X depth b m : ℕ}

theorem amount_finite (groups : 1 ≤ s) (lb : 1 ≤ b) (size : n ≤ k*b)
    (time : k ≤ C*g) (fixed : f ≤ b) (height : depth ≤ 4*logK k)
    (sum : X ≤ s*b) (cube : n ≤ k^3) :
    X + amount n g depth s f X ≤ s*b*(100*(C+1)*logK k) := by
  let L := logK k
  have large : 1 ≤ L := Nat.succ_pos _
  have logs : Nat.log 2 n + 1 ≤ 3*L := PickScale.log_le cube
  have bound : n ≤ C*b*g := size.trans ((Nat.mul_le_mul_right b time).trans_eq (by ring))
  have div : n/g ≤ C*b := Nat.div_le_of_le_mul (by rw [Nat.mul_comm g]; exact bound)
  have grid : receivers n g f ≤ (2*C+3)*b := by
    unfold receivers
    rw [Nat.add_mul,Nat.mul_assoc 2 C b]
    omega
  have sb : b ≤ s*b := Nat.le_mul_of_pos_left _ groups
  have largeGrid : receivers n g f + 3*X ≤ (2*C+6)*(s*b) := by
    calc
      _ ≤ (2*C+3)*(s*b)+3*(s*b) :=
        Nat.add_le_add (grid.trans (Nat.mul_le_mul_left _ sb)) (Nat.mul_le_mul_left _ sum)
      _ = _ := by ring
  have front : ((Nat.log 2 n + 1)*(4*n)+n)/g ≤ 13*L*C*(s*b) := by
    refine le_trans ?_ (Nat.mul_le_mul_left (13*L*C) sb)
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ (3*L)*(4*(C*b*g)) + L*(C*b*g) :=
        Nat.add_le_add (Nat.mul_le_mul logs (Nat.mul_le_mul_left _ bound))
          (bound.trans (Nat.le_mul_of_pos_left _ large))
      _ = _ := by ring
  have base : s*receivers n g f ≤ L*s*((2*C+3)*b) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ large) grid
  unfold amount lists
  calc
    _ ≤ L*(s*b) +
        (2*(L*s*((2*C+3)*b)+(4*L)*((2*C+6)*(s*b)))+13*L*C*(s*b)) :=
      Nat.add_le_add (sum.trans (Nat.le_mul_of_pos_left _ large))
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add base
          (Nat.mul_le_mul height largeGrid))) front)
    _ = s*b*((33*C+55)*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L (by omega))

structure Scale (ξ : ℝ) (C k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  one : 1 ≤ (k:ℝ)
  margin : 2 ≤ (k:ℝ)^(ξ/8)
  absorb : 100*((C:ℝ)+1)*(logK k : ℝ) ≤ (k:ℝ)^(ξ/4)

theorem eventually_scale (pos : 0 < ξ) (small : ξ ≤ 1/1000) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, Scale ξ C k := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Parents.eventually_power (show 0 < ξ/8 by positivity) 2,
    ClockBill.eventually_polylog 1 (100*((C:ℝ)+1)) (show 0 < ξ/4 by positivity)] with k hk a b
  exact ⟨pos,small,by exact_mod_cast hk,a,by simpa only [pow_one] using b⟩

namespace Scale

variable (sc : Scale ξ C k)
include sc

theorem total_le (δlo : 0 ≤ δ) (δhi : δ ≤ ξ/100) (groups : 1 ≤ s)
    (size : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (time : k ≤ C*g)
    (fixed : (f:ℝ) ≤ (k:ℝ)^(2-ξ+δ)) (height : depth ≤ 4*logK k)
    (sum : (X:ℝ) ≤ s*(k:ℝ)^(2-ξ+δ)) (mass : (s:ℝ)*(k:ℝ)^(1-δ) ≤ m) :
    ((X + amount n g depth s f X : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
  have kp := zero_lt_one.trans_le sc.one
  let b := ⌊(k:ℝ)^(2-ξ+δ+ξ/8)⌋₊
  have large : (k:ℝ)^(2-ξ+δ) ≤ b :=
    Parents.rpow_le_floor sc.one sc.margin (by linarith only [sc.small,δlo]) le_rfl
  have bpos : 1 ≤ b := by
    have hh := (one_le_rpow sc.one (show 0 ≤ 2-ξ+δ by linarith only [sc.small,δlo])).trans large
    exact_mod_cast hh
  have bound : n ≤ k*b := by
    have calc' : (n:ℝ) ≤ (k:ℝ)*b := by
      refine size.trans ?_
      rw [show 3-ξ = 1+(2-ξ) by ring,rpow_add kp,rpow_one]
      exact mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le sc.one (le_add_of_nonneg_right δlo)).trans large) kp.le
    exact_mod_cast calc'
  have cube : n ≤ k^3 := by
    have lim := size.trans (rpow_le_rpow_of_exponent_le sc.one (show 3-ξ ≤ (3:ℝ)
      by linarith only [sc.pos]))
    norm_num at lim
    exact_mod_cast lim
  have num : f ≤ b := by exact_mod_cast fixed.trans large
  have pay : X ≤ s*b := by
    exact_mod_cast sum.trans (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _))
  refine (Nat.cast_le.mpr (amount_finite groups bpos bound time num height pay cube)).trans ?_
  push_cast
  have small : (b:ℝ) ≤ (k:ℝ)^(2-ξ+δ+ξ/8) := Nat.floor_le (rpow_pos_of_pos kp _).le
  calc
    _ ≤ (s:ℝ)*(k:ℝ)^(2-ξ+δ+ξ/8) * (k:ℝ)^(ξ/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)) sc.absorb
        (by positivity) (by positivity)
    _ ≤ (s:ℝ)*(k:ℝ)^(1-δ) * (k:ℝ)^(1-ξ/2) := by
      rw [mul_assoc,mul_assoc,← rpow_add kp,← rpow_add kp]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le sc.one
        (by linarith only [sc.pos,δhi])) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity)

theorem amount_le (δlo : 0 ≤ δ) (δhi : δ ≤ ξ/100) (groups : 1 ≤ s)
    (size : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (time : k ≤ C*g)
    (fixed : (f:ℝ) ≤ (k:ℝ)^(2-ξ+δ)) (height : depth ≤ 4*logK k)
    (sum : (X:ℝ) ≤ s*(k:ℝ)^(2-ξ+δ)) (mass : (s:ℝ)*(k:ℝ)^(1-δ) ≤ m) :
    (amount n g depth s f X : ℝ) ≤ m*(k:ℝ)^(1-ξ/2) :=
  (Nat.cast_le.mpr (Nat.le_add_left _ X)).trans
    (sc.total_le δlo δhi groups size time fixed height sum mass)

end Scale
end LargeTransversals.Upper.Cube.Bisect

end

end
