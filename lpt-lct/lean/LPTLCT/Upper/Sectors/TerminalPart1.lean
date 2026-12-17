module

public import LPTLCT.Upper.Closing.Interface
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

section

noncomputable section

/-!
# A common terminal in each target

An incidence is a pair consisting of a label and a terminal position.
The tests refer to positions on the original track. The group index of
a label and the target index of a terminal are arbitrary natural numbers.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

abbrev Table := Finset (ℕ × ℕ)

def labels (E : Table) := E.image Prod.fst

def points (E : Table) := E.image Prod.snd

def targets (E : Table) (target : ℕ → ℕ) := (points E).image target

def cells (E : Table) (group : ℕ → ℕ) := E.image (fun e => (group e.1,e.2))

def missed (E : Table) (W : Finset ℕ) := E.filter fun e => e.2 ∉ W

/-- Two distinct labels in the same group cannot supply two pairs of
landings in opposite orders in the same target. Either order of the
labels may be the forbidden one. -/
def Direct (E : Table) (group target : ℕ → ℕ) : Prop :=
  ∀ i j, i ≠ j → group i = group j →
    ∀ x y u v, x < y → u < v → target x = target y → target x = target u →
      target x = target v → (i,x) ∈ E → (j,y) ∈ E → (j,u) ∈ E → (i,v) ∈ E → False

/-- A set of suppliers in one group for one terminal. -/
def Supplies (E : Table) (group : ℕ → ℕ) (x : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, (i,x) ∈ E) ∧ ∀ i ∈ S, ∀ j ∈ S, group i = group j

/-- A pair of anchor labels and the code identify the target. The two
groups may coincide. Disjointness of S and T is ensured before applying
the comparison argument. -/
def Coding (R C : ℕ) (E : Table) (group target : ℕ → ℕ) : Prop :=
  ∃ decode : ℕ → ℕ → Fin C → ℕ,
    ∀ x y, x < y → target x = target y →
      ∀ S T : Finset ℕ, S.card = R → T.card = R → Disjoint S T →
        Supplies E group x S → Supplies E group y T →
          ∃ i ∈ S, ∃ j ∈ T, ∃ c, decode i j c = target x

/-- One terminal per target and a bound on the number of discarded
incidences. The terminal set may omit empty targets. -/
def Keeps (E : Table) (target : ℕ → ℕ) (W : Finset ℕ) : Prop :=
  W ⊆ points E ∧ Set.InjOn target (W : Set ℕ)

end LargeTransversals.Upper.Cube.Terminal

end

end

section

/-!
# One incidence per label and target

In each group at most one supplier of a given terminal can also
supply a later terminal in its target. Keeping the last terminal per
label in each target thus costs at most the number of occupied cells.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

variable {E F : Table} {group target : ℕ → ℕ}

def Earlier (E : Table) (target : ℕ → ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ y, e.2 < y ∧ target e.2 = target y ∧ (e.1,y) ∈ E

def Unique (E : Table) (target : ℕ → ℕ) : Prop :=
  ∀ i x y, (i,x) ∈ E → (i,y) ∈ E → target x = target y → x = y

theorem Direct.at_most_one (direct : Direct E group target)
    {i j x : ℕ} (hi : (i,x) ∈ E) (hj : (j,x) ∈ E)
    (gi : group i = group j) (ei : Earlier E target (i,x)) (ej : Earlier E target (j,x)) :
    i = j := by
  obtain ⟨u,hu,eu,iu⟩ := ei
  obtain ⟨v,hv,ev,jv⟩ := ej
  by_contra ne
  exact direct i j ne gi x v x u hv hu ev rfl eu hi jv hj iu

theorem dedup (direct : Direct E group target) :
    ∃ F ⊆ E, Unique F target ∧ (E \ F).card ≤ (cells E group).card := by
  classical
  let F := E.filter (fun e => ¬ Earlier E target e)
  have sub : F ⊆ E := filter_subset _ _
  have early (e) (he : e ∈ E \ F) : Earlier E target e := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_contra h
    exact hn (mem_filter.mpr ⟨he,h⟩)
  refine ⟨F,sub,?_,?_⟩
  · intro i x y hx hy eq
    obtain ⟨hx,nx⟩ := mem_filter.mp hx
    obtain ⟨hy,ny⟩ := mem_filter.mp hy
    rcases lt_trichotomy x y with h | h | h
    · exact (nx ⟨y,h,eq,hy⟩).elim
    · exact h
    · exact (ny ⟨x,h,eq.symm,hx⟩).elim
  · apply card_le_card_of_injOn (fun e => (group e.1,e.2))
    · exact fun _ he => mem_image_of_mem _ (mem_sdiff.mp he).1
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
      obtain ⟨hg,h⟩ := Prod.mk.inj eq
      change x = y at h
      subst y
      exact Prod.ext (direct.at_most_one (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hg
        (early _ hi) (early _ hj)) rfl

theorem Unique.mono (h : Unique E target) (sub : F ⊆ E) : Unique F target :=
  fun i x y hx hy => h i x y (sub hx) (sub hy)

theorem missed_le (E F : Table) (W : Finset ℕ) :
    (missed E W).card ≤ (E \ F).card + (missed F W).card := by
  have s : missed E W ⊆ E \ F ∪ missed F W := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    by_cases h : e ∈ F
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
  exact (card_le_card s).trans (card_union_le _ _)

theorem Supplies.mono {x : ℕ} {S : Finset ℕ}
    (h : Supplies F group x S) (sub : F ⊆ E) : Supplies E group x S :=
  ⟨fun i hi => sub (h.1 i hi),h.2⟩

end LargeTransversals.Upper.Cube.Terminal

end

section

noncomputable section

/-!
# A deterministic partition into equal groups of suppliers

Every full batch consists of R labels of one group reaching one
position. Batches at different positions of the same target also
have disjoint label sets, by keeping only the last incidence.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

abbrev Batch := ℕ × Finset ℕ
abbrev Batches := Finset Batch

def lost (Q : Batches) (W : Finset ℕ) := Q.filter fun q => q.1 ∉ W

structure Packed (R : ℕ) (E : Table) (group target : ℕ → ℕ) (Q : Batches) : Prop where
  size : ∀ q ∈ Q, q.2.card = R
  supplies : ∀ q ∈ Q, Supplies E group q.1 q.2
  apart : ∀ q ∈ Q, ∀ p ∈ Q, target q.1 = target p.1 → q ≠ p → Disjoint q.2 p.2

variable {R : ℕ} {E F : Table} {Q : Batches} {group target : ℕ → ℕ}

theorem Packed.mono (h : Packed R F group target Q) (sub : F ⊆ E) :
    Packed R E group target Q :=
  ⟨h.size,fun q hq => (h.supplies q hq).mono sub,h.apart⟩

def portion (q : Batch) : Table := q.2 ×ˢ {q.1}

theorem mem_portion {i x : ℕ} {q : Batch} : (i,x) ∈ portion q ↔ i ∈ q.2 ∧ x = q.1 := by
  simp [portion,eq_comm]

theorem Supplies.portion_sub {q : Batch} (h : Supplies E group q.1 q.2) : portion q ⊆ E := by
  rintro ⟨i,x⟩ hx
  obtain ⟨hi,rfl⟩ := mem_portion.mp hx
  exact h.1 i hi

theorem batch_or_small (E : Table) (group : ℕ → ℕ) (R : ℕ) :
    (∃ q : Batch, q.2.card = R ∧ Supplies E group q.1 q.2) ∨
    E.card ≤ (R-1)*(cells E group).card := by
  let key : ℕ × ℕ → ℕ × ℕ := fun e => (group e.1,e.2)
  by_cases big : ∃ b ∈ cells E group, R ≤ (E.filter fun e => key e = b).card
  · obtain ⟨⟨g,x⟩,_,h⟩ := big
    obtain ⟨A,sub,card⟩ := exists_subset_card_eq h
    have hit (e) (he : e ∈ A) : e ∈ E ∧ group e.1 = g ∧ e.2 = x := by
      obtain ⟨hm,eq⟩ := mem_filter.mp (sub he)
      exact ⟨hm,Prod.mk.inj eq⟩
    have inj : Set.InjOn Prod.fst (A : Set (ℕ × ℕ)) :=
      fun _ he _ hf eq => Prod.ext eq ((hit _ he).2.2.trans (hit _ hf).2.2.symm)
    have prop (i) (hi : i ∈ A.image Prod.fst) : (i,x) ∈ E ∧ group i = g := by
      obtain ⟨⟨j,y⟩,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨e,hg,hx⟩ := hit _ hj
      change y = x at hx
      exact ⟨hx ▸ e,hg⟩
    exact .inl ⟨(x,A.image Prod.fst),(card_image_of_injOn inj).trans card,
      fun i hi => (prop i hi).1, fun i hi j hj => (prop i hi).2.trans (prop j hj).2.symm⟩
  · right
    apply card_le_mul_card_image (f := key) E (R-1)
    intro b hb
    have he : ¬ R ≤ (E.filter fun e => key e = b).card := fun gt => big ⟨b,hb,gt⟩
    omega

theorem extend {q : Batch} (one : Unique E target) (sq : q.2.card = R)
    (hq : Supplies E group q.1 q.2)
    (h : Packed R (E \ portion q) group target Q) :
    Packed R E group target (insert q Q) := by
  have old := h.mono sdiff_subset
  have no (p) (hp : p ∈ Q) (e : target q.1 = target p.1) : Disjoint q.2 p.2 := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨he,hn⟩ := mem_sdiff.mp ((h.supplies _ hp).1 i hj)
    have eq := one i _ _ (hq.1 i hi) he e
    exact hn (mem_portion.mpr ⟨hi,eq.symm⟩)
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact sq
    · exact old.size _ hp
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hq
    · exact old.supplies _ hp
  · intro x hx y hy e ne
    rcases mem_insert.mp hx with rfl | hx'
    · exact no _ ((mem_insert.mp hy).resolve_left ne.symm) e
    rcases mem_insert.mp hy with rfl | hy'
    · exact (no _ hx' e.symm).symm
    exact old.apart _ hx' _ hy' e ne

theorem loss_step {q : Batch} (sz : q.2.card = R) (fresh : q ∉ Q)
    (W : Finset ℕ) (b : ℕ)
    (loss : (missed (E \ portion q) W).card ≤ b + R*(lost Q W).card) :
    (missed E W).card ≤ b + R*(lost (insert q Q) W).card := by
  by_cases keep : q.1 ∈ W
  · have sub : missed E W ⊆ missed (E \ portion q) W := by
      rintro ⟨i,x⟩ he
      obtain ⟨hm,hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨hm,fun e => hx ((mem_portion.mp e).2.symm ▸ keep)⟩,hx⟩
    exact (card_le_card sub).trans (by simpa [lost,filter_insert,keep] using loss)
  · have sub : missed E W ⊆ portion q ∪ missed (E \ portion q) W := by
      intro e he
      obtain ⟨hm,hx⟩ := mem_filter.mp he
      by_cases hp : e ∈ portion q
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hp⟩,hx⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have card : (portion q).card = R := by simp [portion,sz]
    have new : (lost (insert q Q) W).card = (lost Q W).card+1 := by
      have h : q ∉ lost Q W := fun h => fresh (mem_filter.mp h).1
      have add : lost (insert q Q) W = insert q (lost Q W) := by
        simp [lost,filter_insert,keep]
      rw [add,card_insert_of_notMem h]
    rw [new,Nat.mul_succ]
    omega

theorem full_batches (one : Unique E target) (group : ℕ → ℕ) (pos : 0 < R) :
    ∃ Q, Packed R E group target Q ∧ ∀ W,
      (missed E W).card ≤ (R-1)*(cells E group).card + R*(lost Q W).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases batch_or_small E group R with ⟨q,sq,hq⟩ | small
    · let F := E \ portion q
      have sub : F ⊆ E := sdiff_subset
      obtain ⟨i,hi⟩ := card_pos.mp (pos.trans_eq sq.symm)
      have ss : F ⊂ E := ⟨sub,fun e => (mem_sdiff.mp (e (hq.1 i hi))).2
        (mem_portion.mpr ⟨hi,rfl⟩)⟩
      obtain ⟨Q,h,loss⟩ := ih F ss (one.mono sub)
      have fresh : q ∉ Q := fun hq' => (mem_sdiff.mp ((h.supplies q hq').1 i hi)).2
        (mem_portion.mpr ⟨hi,rfl⟩)
      refine ⟨insert q Q,extend one sq hq h,fun W => loss_step sq fresh W _ ?_⟩
      have le : (cells F group).card ≤ (cells E group).card :=
        card_le_card (image_subset_image sub)
      exact (loss W).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
    · exact ⟨∅,⟨by simp,by simp,by simp⟩,fun W =>
        (card_le_card (filter_subset _ E)).trans (small.trans (Nat.le_add_right _ _))⟩

theorem pack (direct : Direct E group target) (pos : 0 < R) :
    ∃ Q, Packed R E group target Q ∧ ∀ W,
      (missed E W).card ≤ R*(cells E group).card + R*(lost Q W).card := by
  obtain ⟨F,sub,one,cut⟩ := dedup direct
  obtain ⟨Q,h,loss⟩ := full_batches one group pos
  have le : (cells F group).card ≤ (cells E group).card := card_le_card (image_subset_image sub)
  refine ⟨Q,h.mono sub,fun W => ?_⟩
  have b := Nat.mul_le_mul_left (R-1) le
  have e : (R-1)*(cells E group).card + (cells E group).card = R*(cells E group).card := by
    rw [← Nat.succ_mul,show (R-1).succ = R by omega]
  have m := missed_le E F W
  have l := loss W
  omega

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Counting ordered pairs of batches ending at different terminals

The decoding function recovers the target from the code and its two
anchors. Within that target, each anchor belongs to just one batch.
The orientation bit allows us to count ordered pairs.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

def cross (Q : Batches) (target : ℕ → ℕ) :=
  (Q ×ˢ Q).filter fun e => target e.1.1 = target e.2.1 ∧ e.1.1 ≠ e.2.1

variable {E : Table} {Q : Batches} {group target : ℕ → ℕ} {R C : ℕ}
  {a b : Batch}

theorem mem_cross : (a,b) ∈ cross Q target ↔
    a ∈ Q ∧ b ∈ Q ∧ target a.1 = target b.1 ∧ a.1 ≠ b.1 := by
  simp [cross,and_assoc]

theorem Packed.unique (h : Packed R E group target Q) (ha : a ∈ Q) (hb : b ∈ Q)
    (same : target a.1 = target b.1) {i : ℕ} (ia : i ∈ a.2) (ib : i ∈ b.2) :
    a = b := by
  by_contra ne
  exact disjoint_left.mp (h.apart a ha b hb same ne) ia ib

abbrev Key (C : ℕ) := (ℕ × ℕ) × (Fin C × Bool)

def keys (E : Table) (C : ℕ) : Finset (Key C) :=
  (labels E ×ˢ labels E) ×ˢ univ

def read (decoder : ℕ → ℕ → Fin C → ℕ) (k : Key C) :=
  if k.2.2 then decoder k.1.1 k.1.2 k.2.1 else decoder k.1.2 k.1.1 k.2.1

theorem cross_le (code : Coding R C E group target) (h : Packed R E group target Q) :
    (cross Q target).card ≤ (labels E).card^2 * (C*2) := by
  obtain ⟨decoder,get⟩ := code
  have pick (e : Batch × Batch) (he : e ∈ cross Q target) :
      ∃ k ∈ keys E C, k.1.1 ∈ e.1.2 ∧ k.1.2 ∈ e.2.2 ∧ read decoder k = target e.1.1 := by
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,eq,ne⟩ := mem_cross.mp he
    have sa := h.supplies a ha
    have sb := h.supplies b hb
    have dis := h.apart a ha b hb eq fun e => ne (congrArg Prod.fst e)
    have legal (i) (hi : i ∈ a.2) (j) (hj : j ∈ b.2) (c : Fin C) (d : Bool) :
        ((i,j),(c,d)) ∈ keys E C :=
      mem_product.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨(i,a.1),sa.1 i hi,rfl⟩,
        mem_image.mpr ⟨(j,b.1),sb.1 j hj,rfl⟩⟩,mem_univ _⟩
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨i,hi,j,hj,c,hc⟩ :=
        get a.1 b.1 lt eq _ _ (h.size a ha) (h.size b hb) dis sa sb
      exact ⟨_,legal _ hi _ hj c true,hi,hj,hc⟩
    · obtain ⟨j,hj,i,hi,c,hc⟩ :=
        get b.1 a.1 lt eq.symm _ _ (h.size b hb) (h.size a ha) dis.symm sb sa
      exact ⟨_,legal _ hi _ hj c false,hi,hj,hc.trans eq.symm⟩
  choose f hf using pick
  have bound : (cross Q target).attach.card ≤ (keys E C).card := by
    apply card_le_card_of_injOn (fun e => f e.1 e.2)
    · exact fun e _ => (hf e.1 e.2).1
    · intro a _ b _ eq
      change f a.1 a.2 = f b.1 b.2 at eq
      obtain ⟨ha,hb,ea,_⟩ := mem_cross.mp a.2
      obtain ⟨hc,hd,eb,_⟩ := mem_cross.mp b.2
      obtain ⟨_,i,j,t⟩ := hf a.1 a.2
      obtain ⟨_,i',j',t'⟩ := hf b.1 b.2
      rw [eq] at i j t
      have same := t.symm.trans t'
      exact Subtype.ext (Prod.ext (h.unique ha hc same i i')
        (h.unique hb hd (ea.symm.trans (same.trans eb)) j j'))
  simpa only [card_attach,keys,card_product,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,pow_two] using bound

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Retaining one terminal per target

Keep a terminal supporting the largest number of full batches in
its target. Each discarded batch pairs with at least as many batches
at other terminals as the total number of discarded batches there.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

variable {E : Table} {Q : Batches} {group target : ℕ → ℕ} {R C : ℕ}
    {W : Finset ℕ} {a : Batch} {t x : ℕ}

def weight (Q : Batches) (x : ℕ) := (Q.filter fun a => a.1 = x).card

def part (Q : Batches) (target : ℕ → ℕ) (t : ℕ) :=
  Q.filter fun a => target a.1 = t

def pairPart (Q : Batches) (target : ℕ → ℕ) (t : ℕ) :=
  (cross Q target).filter fun e => target e.1.1 = t

theorem Packed.point (p : Packed R E group target Q) (hr : 0 < R) (ha : a ∈ Q) :
    a.1 ∈ points E := by
  obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_eq (p.size a ha).symm)
  exact mem_image.mpr ⟨_,(p.supplies a ha).1 i hi,rfl⟩

theorem choose_points (E : Table) (Q : Batches) (target : ℕ → ℕ) :
    ∃ W, Keeps E target W ∧
      ∀ t ∈ targets E target, ∃ x ∈ W, target x = t ∧
        ∀ y ∈ points E, target y = t → weight Q y ≤ weight Q x := by
  classical
  have one (t) (ht : t ∈ targets E target) :
      ∃ x ∈ points E, target x = t ∧
        ∀ y ∈ points E, target y = t → weight Q y ≤ weight Q x := by
    obtain ⟨y,hy,hty⟩ := mem_image.mp ht
    have hn : ((points E).filter fun v => target v = t).Nonempty :=
      ⟨y,mem_filter.mpr ⟨hy,hty⟩⟩
    obtain ⟨x,hx,great⟩ := exists_max_image _ (weight Q) hn
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,fun z hz e =>
      great z (mem_filter.mpr ⟨hz,e⟩)⟩
  choose! f h using one
  refine ⟨(targets E target).image f,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (h _ ht).1
  · intro x hx y hy eq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact congrArg f (((h _ ht).2.1.symm.trans eq).trans (h _ hu).2.1)
  · exact fun t ht => ⟨f t,mem_image_of_mem _ ht,(h t ht).2⟩

theorem loss_weight (hx : x ∈ W) (ex : target x = t) :
    (part (lost Q W) target t).card + weight Q x ≤ (part Q target t).card := by
  let A := part (lost Q W) target t
  let B := Q.filter fun a => a.1 = x
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hq hq'
    have hn := (mem_filter.mp (mem_filter.mp hq).1).2
    exact hn ((mem_filter.mp hq').2.symm ▸ hx)
  change A.card + B.card ≤ _
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with a1 | a2
  · obtain ⟨l,e⟩ := mem_filter.mp a1
    exact mem_filter.mpr ⟨(mem_filter.mp l).1,e⟩
  · obtain ⟨hm,h⟩ := mem_filter.mp a2
    exact mem_filter.mpr ⟨hm,(congrArg target h).trans ex⟩

theorem alternatives (ha : a ∈ part Q target t) :
    (part Q target t).card ≤
      ((pairPart Q target t).filter fun e => e.1 = a).card + weight Q a.1 := by
  let S := part Q target t
  let B := Q.filter fun b => b.1 = a.1
  have le : (S \ B).card ≤ ((pairPart Q target t).filter fun e => e.1 = a).card := by
    apply card_le_card_of_injOn (fun b => (a,b))
    · intro b hb
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
      obtain ⟨hbm,be⟩ := mem_filter.mp hb
      obtain ⟨ham,ae⟩ := mem_filter.mp ha
      have ne : a.1 ≠ b.1 := fun h => hn (mem_filter.mpr ⟨hbm,h.symm⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_cross.mpr ⟨ham,hbm,ae.trans be.symm,ne⟩,ae⟩,rfl⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e
  exact (card_le_card_sdiff_add_card (s := S) (t := B)).trans (Nat.add_le_add_right le _)

theorem loss_sq (h : Packed R E group target Q) (hr : 0 < R) (hx : x ∈ W)
    (ex : target x = t) (maximal : ∀ y ∈ points E, target y = t → weight Q y ≤ weight Q x) :
    (part (lost Q W) target t).card^2 ≤ (pairPart Q target t).card := by
  let L := part (lost Q W) target t
  let P := pairPart Q target t
  have le (a) (ha : a ∈ L) : L.card ≤ (P.filter fun e => e.1 = a).card := by
    obtain ⟨hl,ae⟩ := mem_filter.mp ha
    have ham := (mem_filter.mp hl).1
    have m := maximal _ (h.point hr ham) ae
    have o := alternatives (Q := Q) (target := target) (a := a) (mem_filter.mpr ⟨ham,ae⟩)
    have r := loss_weight (Q := Q) hx ex
    change L.card + _ ≤ _ at r
    change _ ≤ (P.filter fun e => e.1 = a).card + _ at o
    omega
  rw [pow_two]
  calc
    L.card * L.card ≤ ∑ a ∈ L, (P.filter fun e => e.1 = a).card :=
      card_nsmul_le_sum _ _ _ le
    _ = (P.filter fun e => e.1 ∈ L).card := sum_card_fiberwise_eq_card_filter P L Prod.fst
    _ ≤ P.card := card_le_card (filter_subset _ _)

theorem select (h : Packed R E group target Q) (hr : 0 < R) :
    ∃ W, Keeps E target W ∧
      (lost Q W).card^2 ≤ (targets E target).card * (cross Q target).card := by
  obtain ⟨W,ok,hW⟩ := choose_points E Q target
  let T := targets E target
  let b (t : ℕ) := (part (lost Q W) target t).card
  let c (t : ℕ) := (pairPart Q target t).card
  have sumB : (lost Q W).card = ∑ t ∈ T, b t :=
    card_eq_sum_card_fiberwise (f := fun a : Batch => target a.1)
      (fun _ ha => mem_image_of_mem _ (h.point hr (mem_filter.mp ha).1))
  have sumC : (cross Q target).card = ∑ t ∈ T, c t :=
    card_eq_sum_card_fiberwise (f := fun p : Batch × Batch => target p.1.1)
      (fun _ hp => mem_image_of_mem _ (h.point hr (mem_cross.mp hp).1))
  have step : ∀ t ∈ T, b t ^ 2 ≤ 1 * c t := by
    intro t ht
    obtain ⟨x,hx,ex,m⟩ := hW t ht
    rw [one_mul]
    exact loss_sq h hr hx ex m
  refine ⟨W,ok,?_⟩
  rw [sumB,sumC]
  have le := sum_sq_le_sum_mul_sum_of_sq_le_mul T (f := fun _ => 1) (g := c)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) step
  simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_id] using le

theorem count (direct : Direct E group target) (code : Coding R C E group target)
    (hr : 0 < R) :
    ∃ W L, Keeps E target W ∧
      (missed E W).card ≤ R*(cells E group).card + R*L ∧
      L^2 ≤ (targets E target).card * ((labels E).card^2 * (C*2)) := by
  obtain ⟨Q,h,loss⟩ := pack direct hr
  obtain ⟨W,ok,le⟩ := select h hr
  exact ⟨W,(lost Q W).card,ok,loss W,le.trans (Nat.mul_le_mul_left _ (cross_le code h))⟩

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# The loss in retaining one terminal per target

Both the supply threshold and the number of unanchored codes may be
small powers of k. The resulting loss has polynomial slack uniformly
over the current number of rows.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Real Filter

structure Large (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  base : 1 ≤ (k : ℝ)
  two : 2 ≤ (k : ℝ)^(η ξ)
  log : (logK k : ℝ) ≤ (k : ℝ)^(η ξ)

variable {ξ : ℝ} {k m R C L : ℕ} {E : Table} {group target : ℕ → ℕ}

theorem eventually_large (pos : 0 < ξ) : ∀ᶠ k : ℕ in atTop, Large ξ k := by
  have hp : 0 < η ξ := by unfold η; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),Parents.eventually_power hp 2,
      Parents.eventually_log hp] with k base two log
  exact ⟨pos,by exact_mod_cast base,two,log k (Nat.le_self_pow (by decide) _)⟩

namespace Large

variable (h : Large ξ k)
include h

theorem kpos : 0 < (k:ℝ) := zero_lt_one.trans_le h.base

theorem eta : 0 < η ξ := by unfold η; exact div_pos h.pos (by norm_num)

theorem root_bound {A N : ℕ}
    (num : (N:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ)) (mass : A ≤ m)
    (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ)) (cross : L^2 ≤ N * (A^2 * (C*2))) :
    (L:ℝ) ≤ m * (k:ℝ)^(1-ξ/2+4*η ξ) := by
  have le : (L:ℝ)^2 ≤ (N:ℝ)*((A:ℝ)^2*((C:ℝ)*2)) := by exact_mod_cast cross
  have a : (A:ℝ) ≤ m := by exact_mod_cast mass
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (k:ℝ)^(2-ξ+5*η ξ) * ((m:ℝ)^2 * ((k:ℝ)^(η ξ) * (k:ℝ)^(η ξ))) :=
      le.trans (mul_le_mul num
        (mul_le_mul (pow_le_pow_left₀ (by positivity) a _)
          (mul_le_mul codes h.two (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity))
    _ = (m:ℝ)^2 * (k:ℝ)^(2-ξ+7*η ξ) := by
      rw [mul_left_comm,← rpow_add h.kpos,← rpow_add h.kpos]
      ring_nf
    _ ≤ _ := by
      rw [mul_pow,← rpow_mul_natCast h.kpos.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le h.base
      push_cast
      linarith [h.eta]

theorem account {B : ℕ}
    (cells : (B:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ))
    (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ))
    (lost : (L:ℝ) ≤ m * (k:ℝ)^(1-ξ/2+4*η ξ)) :
    (R:ℝ)*B + (R:ℝ)*L ≤ m * (k:ℝ)^(1-ξ/2+6*η ξ) := by
  let t := (k:ℝ)^(1-ξ/2+4*η ξ)
  have small : (B:ℝ) ≤ m * t := by
    apply cells.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_le h.base
    unfold η
    linarith [h.pos]
  have le : (B:ℝ) + L ≤ (k:ℝ)^(η ξ)*(m*t) := by
    apply (add_le_add small lost).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right h.two (by unfold t; positivity)
  rw [← mul_add]
  calc
    _ ≤ (k:ℝ)^(η ξ) * ((k:ℝ)^(η ξ)*(m*t)) :=
      mul_le_mul rate le (by positivity) (by positivity)
    _ = _ := by
      unfold t
      rw [← mul_assoc,mul_left_comm,← rpow_add h.kpos,← rpow_add h.kpos]
      ring_nf

theorem relax : (k:ℝ)^(1-ξ/2+6*η ξ) ≤ (k:ℝ)^(1-ξ/3) := by
  apply rpow_le_rpow_of_exponent_le h.base
  unfold η
  linarith [h.pos]

end Large

theorem bound_sharp (h : Large ξ k)
    (direct : Direct E group target) (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (instances : ((cells E group).card:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/2+6*η ξ) := by
  obtain ⟨W,L,ok,drop,cross⟩ := count direct code hr
  have cost := h.account instances rate (h.root_bound num mass codes cross)
  exact ⟨W,ok,(show ((missed E W).card:ℝ) ≤ _ from by exact_mod_cast drop).trans cost⟩

theorem bound (h : Large ξ k)
    (direct : Direct E group target) (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (instances : ((cells E group).card:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/3) := by
  obtain ⟨W,ok,drop⟩ := bound_sharp h direct code hr rate codes mass num instances
  exact ⟨W,ok,drop.trans (mul_le_mul_of_nonneg_left h.relax (by positivity))⟩

end LargeTransversals.Upper.Cube.Terminal

end

end
