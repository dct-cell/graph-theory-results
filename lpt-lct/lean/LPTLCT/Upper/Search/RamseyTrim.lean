module

public import LPTLCT.Upper.Search.Split
public import LPTLCT.Upper.Physical.SamplePlan
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Choose
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

section

/-!
# Ordered finite Ramsey extraction

An ordered pair is queried only in increasing order. A sequence on which
the color of a pair depends just on its first element is obtained by
iteratively retaining a largest color class above the minimum.
-/

namespace LargeTransversals.Upper.Search.Ramsey

open Finset

variable {C : Type*} [Fintype C] {α : Type*} [LinearOrder α]

/-- A sufficient number of indices to retain `n` homogeneous ones. -/
def R (C : Type*) [Fintype C] (n : ℕ) : ℕ :=
  (Fintype.card C + 1) ^ (Fintype.card C * n)

theorem R_pos (C : Type*) [Fintype C] (n : ℕ) : 0 < R C n :=
  Nat.pow_pos (Nat.succ_pos _)

theorem R_mono (C : Type*) [Fintype C] : Monotone (R C) :=
  fun _ _ h => Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ h)

theorem mono {D : Type*} [Fintype D] {n m : ℕ}
    (h : Fintype.card C ≤ Fintype.card D) (h' : n ≤ m) : R C n ≤ R D m :=
  le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h h'))

private theorem fan (f : α → α → C) (m : ℕ) (S : Finset α)
    (h : (Fintype.card C + 1) ^ m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∃ c : α → C, ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = c x := by
  classical
  induction m generalizing S with
  | zero =>
    exact ⟨∅, empty_subset _, card_empty, fun x => f x x, by simp⟩
  | succ m ih =>
    have hs : S.Nonempty := card_pos.mp ((Nat.pow_pos (Nat.succ_pos _)).trans_le h)
    let a := S.min' hs
    have ha : a ∈ S := min'_mem _ _
    have hsize : (univ : Finset C).card * (Fintype.card C + 1) ^ m ≤
        (S.erase a).card := by
      rw [card_univ, card_erase_of_mem ha]
      rw [pow_succ', Nat.add_mul, Nat.one_mul] at h
      have : 0 < (Fintype.card C + 1)^m := Nat.pow_pos (Nat.succ_pos _)
      omega
    obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := f a) (fun _ _ => mem_univ _) ⟨f a a, mem_univ _⟩ hsize
    obtain ⟨T, ht, hcard, c, hc⟩ := ih _ hb
    have hta : a ∉ T := fun ha' => (mem_erase.mp (mem_filter.mp (ht ha')).1).1 rfl
    have hts : T ⊆ S := fun _ hx => (mem_erase.mp (mem_filter.mp (ht hx)).1).2
    refine ⟨insert a T, insert_subset ha hts, by rw [card_insert_of_notMem hta, hcard],
      (fun x => if x = a then b else c x), ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx
    · have hy' := (mem_insert.mp hy).resolve_left hxy.ne'
      simpa using (mem_filter.mp (ht hy')).2
    · have hxa : x ≠ a := ne_of_mem_of_not_mem hx hta
      have hya : y ≠ a := (lt_of_le_of_lt (min'_le S _ (hts hx)) hxy).ne'
      simpa [hxa] using hc _ hx _ ((mem_insert.mp hy).resolve_left hya) hxy

/-- Extract from a finite ordered set, enumerating the result in increasing order. -/
theorem homogeneous_finset {n : ℕ} {S : Finset α} (h : R C n ≤ S.card)
    (f : α → α → C) :
    ∃ (s : Fin n → α) (c : C), StrictMono s ∧ (∀ i, s i ∈ S) ∧
      ∀ i j, i < j → f (s i) (s j) = c := by
  classical
  obtain ⟨T, ht, hcard, g, hg⟩ := fan f (Fintype.card C * n) S h
  obtain ⟨a, _⟩ := card_pos.mp ((R_pos C n).trans_le h)
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (n := n) (f := g) (fun _ _ => mem_univ _) ⟨f a a, mem_univ _⟩
    (by rw [card_univ, hcard])
  let U := T.filter (fun x => g x = b)
  let s : Fin n → α := fun i => U.orderEmbOfFin rfl (i.castLE hb)
  have hu (i) : s i ∈ T ∧ g (s i) = b := mem_filter.mp (U.orderEmbOfFin_mem rfl _)
  have sm : StrictMono s := fun _ _ hij => (U.orderEmbOfFin rfl).strictMono hij
  exact ⟨s, b, sm, fun i => ht (hu i).1,
    fun i j hij => (hg _ (hu i).1 _ (hu j).1 (sm hij)).trans (hu i).2⟩

/-- The ordered pair theorem for a finite index interval. -/
theorem homogeneous {n N : ℕ} (h : R C n ≤ N) (f : Fin N → Fin N → C) :
    ∃ (s : Fin n → Fin N) (c : C), StrictMono s ∧ ∀ i j, i < j → f (s i) (s j) = c := by
  obtain ⟨s, c, sm, _, same⟩ := homogeneous_finset (S := univ)
    (show R C n ≤ (univ : Finset (Fin N)).card by simpa using h) f
  exact ⟨s, c, sm, same⟩

/-- Number of slots needed for the comparison argument in rail substitution. -/
def matrixBound (r : ℕ) : ℕ := R (Fin r → Fin r → Bool) r

theorem matrixBound_pos (r : ℕ) : 0 < matrixBound r := R_pos _ _

theorem matrixBound_mono : Monotone matrixBound := by
  intro r t h
  apply mono (C := Fin r → Fin r → Bool) (D := Fin t → Fin t → Bool) _ h
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) _)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h)

/-- All comparisons between labels at different slots are independent of the
choice of slots, subject to the order of those slots. -/
theorem matrix {r N : ℕ} (h : matrixBound r ≤ N) (x : Fin N → Fin r → α) :
    ∃ s : Fin r → Fin N, StrictMono s ∧ ∀ i j a b, i < j → a < b →
      ∀ u v, (x (s i) u < x (s j) v ↔ x (s a) u < x (s b) v) := by
  obtain ⟨s, _, sm, same⟩ := homogeneous (C := Fin r → Fin r → Bool) (n := r) h
    (fun i j u v => decide (x i u < x j v))
  refine ⟨s, sm, ?_⟩
  intro i j a b hij hab u v
  have he := congrFun (congrFun ((same i j hij).trans (same a b hab).symm) u) v
  simpa using he

end LargeTransversals.Upper.Search.Ramsey

end

section

/-!
# Ordered parent classes

Use the digits of physical positions in base `B`. At the first level where
many children are individually rich, keep an ordered list of those
children. To count different lists, charge a class to its parents in the
first retained child, recording the depth and the ordered list of digits.
The parent itself determines both the sector and the node at this depth.
-/

namespace LargeTransversals.Upper.Search

open Finset

/-- The list of child addresses is common to a whole class of gates. -/
structure ParentClass (H B r : ℕ) where
  sector : ℕ
  level : Fin H
  node : ℕ
  digit : Fin r → Fin B
  deriving DecidableEq

variable {H B r b W : ℕ}

namespace ParentClass

/-- A consecutive interval of positions assigned to a child. -/
def slot (c : ParentClass H B r) (i : Fin r) (p : ℕ) : Prop :=
  p / B ^ c.level.val = (c.digit i).val + B * c.node

instance (c : ParentClass H B r) (i : Fin r) (p : ℕ) : Decidable (c.slot i p) := by
  unfold slot
  infer_instance

theorem ordered {c : ParentClass H B r} (hc : StrictMono c.digit)
    {i j : Fin r} {p q : ℕ} (hij : i < j) (hp : c.slot i p) (hq : c.slot j q) :
    p < q := by
  by_contra! h
  have e := Nat.div_le_div_right (c := B ^ c.level.val) h
  unfold slot at hp hq
  rw [hp, hq] at e
  exact (Nat.not_lt_of_ge e) (Nat.add_lt_add_right (hc hij) _)

theorem between {c : ParentClass H B r} {i : Fin r} {p q z : ℕ}
    (hp : c.slot i p) (hq : c.slot i q) (hpz : p ≤ z) (hzq : z ≤ q) :
    c.slot i z := by
  unfold slot at *
  exact le_antisymm ((Nat.div_le_div_right hzq).trans_eq hq)
    (hp ▸ Nat.div_le_div_right hpz)

end ParentClass

namespace Parents

/-- A threshold sufficient to force a rich node of arity `r`. -/
def threshold (r H B b : ℕ) := (r+1)^H * (B*b)

/-- Either there are many large fibers, or one fiber retains enough of the
input for another level. The endpoint is inclusive for large fibers. -/
private theorem step {S : Finset ℕ} (d : ℕ → Fin B)
    (hl : threshold r (H+1) B b < S.card) :
    (∃ i, threshold r H B b < (S.filter fun p => d p = i).card) ∨
    r ≤ (univ.filter fun i => b ≤ (S.filter fun p => d p = i).card).card := by
  classical
  let Y (i : Fin B) := (S.filter fun p => d p = i).card
  let K := threshold r H B b
  by_cases he : ∃ i, K < Y i
  · exact Or.inl he
  right
  by_contra! hm
  let T := univ.filter fun i => b ≤ Y i
  have ht : T.card ≤ r := le_of_lt hm
  have h1 : ∑ i ∈ T, Y i ≤ r * K := by
    calc
      _ ≤ ∑ _i ∈ T, K := sum_le_sum (fun i _ => le_of_not_gt (fun e => he ⟨i, e⟩))
      _ = T.card * K := sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ b ≤ Y i), Y i ≤ K := by
    calc
      _ ≤ ∑ _i ∈ univ.filter (fun i => ¬ b ≤ Y i), b :=
        sum_le_sum (fun _ hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2))
      _ = (univ.filter (fun i => ¬ b ≤ Y i)).card * b := sum_const_nat (fun _ _ => rfl)
      _ ≤ B * b := Nat.mul_le_mul_right b
        (by simpa only [card_univ, Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin B)) (fun i => ¬ b ≤ Y i))
      _ ≤ K := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  have hsum : S.card = ∑ i, Y i :=
    card_eq_sum_card_fiberwise (f := d) (fun _ _ => mem_univ _)
  apply (not_le.mpr hl)
  calc
    S.card = ∑ i, Y i := hsum
    _ = ∑ i ∈ T, Y i + ∑ i ∈ univ.filter (fun i => ¬ b ≤ Y i), Y i :=
      (sum_filter_add_sum_filter_not univ (fun i => b ≤ Y i) Y).symm
    _ ≤ r * K + K := Nat.add_le_add h1 h2
    _ = threshold r (H+1) B b := by
      unfold K threshold
      rw [pow_succ', Nat.mul_assoc, Nat.add_mul, Nat.one_mul]

/-- A set of positions sharing a node at height `H` contains a node below
that height with `r` ordered children, each with `b` positions. -/
theorem branch (hB : 0 < B) (hb : 0 < b) {S : Finset ℕ} {n : ℕ}
    (hc : ∀ p ∈ S, p / B^H = n) (hl : threshold r H B b < S.card) :
    ∃ l < H, ∃ (node : ℕ) (d : Fin r → Fin B), StrictMono d ∧
      ∀ i, b ≤ (S.filter fun p => p / B^l = (d i).val + B*node).card := by
  induction H generalizing S n with
  | zero =>
    have hz : S ⊆ {n} := by
      intro p hp
      simpa using hc p hp
    have hs := card_le_card hz
    simp only [card_singleton] at hs
    simp only [threshold, pow_zero, Nat.one_mul] at hl
    have := Nat.mul_pos hB hb
    omega
  | succ H ih =>
    let digit (p : ℕ) : Fin B := ⟨p / B^H % B, Nat.mod_lt _ hB⟩
    have digit_eq (p) (hp : p ∈ S) : p / B^H = (digit p).val + B * n := by
      have hn : p / B^H / B = n := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact hc _ hp
      rw [← hn]
      exact (Nat.mod_add_div _ _).symm
    rcases step digit hl with ⟨j, hj⟩ | many
    · have sub (p) (hp : p ∈ S.filter (fun z => digit z = j)) :
          p / B^H = j.val + B * n := by
        obtain ⟨hpS, hd⟩ := mem_filter.mp hp
        rw [digit_eq p hpS, hd]
      obtain ⟨l, hl', m, d, hd, hm⟩ := ih sub hj
      refine ⟨l, Nat.lt_succ_of_lt hl', m, d, hd, ?_⟩
      intro i
      exact (hm i).trans (card_le_card (fun _ hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩))
    · let T := univ.filter fun i => b ≤ (S.filter fun p => digit p = i).card
      let d (i : Fin r) : Fin B := T.orderEmbOfFin rfl (i.castLE many)
      refine ⟨H, Nat.lt_succ_self _, n, d,
        fun _ _ hij => (T.orderEmbOfFin rfl).strictMono hij, ?_⟩
      intro i
      have hi : d i ∈ T := T.orderEmbOfFin_mem rfl _
      refine (mem_filter.mp hi).2.trans (card_le_card ?_)
      intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpS, by rw [digit_eq p hpS, he]⟩

/-- Per gate data. Different gates with the same class need not have identical
sets of eligible parents in a given slot. -/
structure Ready (S : Finset ℕ) (w y b : ℕ) (c : ParentClass H B r) : Prop where
  sector : c.sector = y / w
  ordered : StrictMono c.digit
  many : ∀ i, b ≤ (S.filter (c.slot i)).card

variable {G Q : Finset ℕ} {P : ℕ → Finset ℕ} {key : ℕ → ParentClass H B r}

/-- A fixed depth, digit list and parent determine the complete class. -/
private theorem recover (hB : 0 < B) {i : Fin r} {p : ℕ} {c c' : ParentClass H B r}
    (hs : c.sector = c'.sector) (hl : c.level = c'.level) (hd : c.digit = c'.digit)
    (hp : c.slot i p) (hp' : c'.slot i p) : c = c' := by
  unfold ParentClass.slot at hp hp'
  rw [hl, hd] at hp
  have he : c.node = c'.node := Nat.eq_of_mul_eq_mul_left hB
    (Nat.add_left_cancel (hp.symm.trans hp'))
  cases c
  cases c'
  congr

/-- Charge distinct classes to the parents in their first chosen slot. -/
theorem count (hB : 0 < B) (hr : 0 < r)
    (root : ∀ y ∈ G, P y ⊆ Q)
    (sector : ∀ y ∈ G, ∀ p ∈ P y, p / W = y / W)
    (hk : ∀ y ∈ G, Ready (P y) W y b (key y)) :
    (G.image key).card * b ≤ H * B ^ r * Q.card := by
  let i : Fin r := ⟨0, hr⟩
  let S (c : ParentClass H B r) := Q.filter fun p => p / W = c.sector ∧ c.slot i p
  have hs (c) (hc : c ∈ G.image key) : b ≤ (S c).card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    refine ((hk y hy).many i).trans (card_le_card ?_)
    intro p hp
    obtain ⟨hp', hslot⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨root y hy hp', (sector y hy p hp').trans (hk y hy).sector.symm, hslot⟩
  let T := (G.image key).sigma S
  let U := (univ : Finset (Fin H × (Fin r → Fin B))) ×ˢ Q
  have hc : T.card ≤ U.card := by
    apply card_le_card_of_injOn (fun e => ((e.1.level, e.1.digit), e.2))
    · intro e he
      exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp he).2).1⟩
    · rintro ⟨c,p⟩ he ⟨c',p'⟩ he' eq
      obtain ⟨⟨hl, hd⟩, hpp⟩ := Prod.mk.inj eq |>.imp_left Prod.mk.inj
      change p = p' at hpp
      subst p'
      have h1 := (mem_filter.mp (mem_sigma.mp he).2).2
      have h2 := (mem_filter.mp (mem_sigma.mp he').2).2
      have e : c = c' := recover hB (h1.1.symm.trans h2.1) hl hd h1.2 h2.2
      subst c'
      rfl
  calc
    (G.image key).card * b = ∑ _c ∈ G.image key, b := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ c ∈ G.image key, (S c).card := sum_le_sum hs
    _ = T.card := (card_sigma _ _).symm
    _ ≤ U.card := hc
    _ = H * B^r * Q.card := by
      simp only [U, card_product, card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin]

/-- Simultaneously choose parent classes at a fixed arity and height.
Only the chosen parents must lie below the coordinate bound. -/
theorem classify (hH : 0 < H) (hB : 0 < B) (hr : 0 < r) (hb : 0 < b)
    (root : ∀ y ∈ G, P y ⊆ Q)
    (sector : ∀ y ∈ G, ∀ p ∈ P y, p / W = y / W)
    (size : ∀ y ∈ G, ∀ p ∈ P y, p < B^H)
    (many : ∀ y ∈ G, threshold r H B b < (P y).card) :
    ∃ key : ℕ → ParentClass H B r, (∀ y ∈ G, Ready (P y) W y b (key y)) ∧
      (G.image key).card * b ≤ H * B^r * Q.card := by
  have one (y) (hy : y ∈ G) : ∃ c : ParentClass H B r, Ready (P y) W y b c := by
    obtain ⟨l, hl, n, d, hd, hm⟩ := branch hB hb
      (fun p hp => Nat.div_eq_of_lt (size y hy p hp)) (many y hy)
    exact ⟨⟨y / W, ⟨l, hl⟩, n, d⟩, rfl, hd, hm⟩
  let _ : Nonempty (ParentClass H B r) := ⟨⟨0, ⟨0,hH⟩, 0, fun _ => ⟨0,hB⟩⟩⟩
  choose! key hk using one
  exact ⟨key, hk, count hB hr root sector hk⟩

end Parents
end LargeTransversals.Upper.Search

end

section

/-!
# Parent classes in separated sectors

The two levels of division use the same physical coordinates. All gates
with a given key have the same sector. For each such gate the available
parents lie in common ordered slots on the opposite side of that sector.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset

/-- A family of ordered parent lists, prior to reserving older labels. -/
structure Grouping (gates : Finset ℕ) (parents : ℕ → Finset ℕ)
    (L r b : ℕ) (bound : ℝ) where
  d : ℕ
  sign : Bool
  keep : Finset ℕ
  pool : ℕ → Finset ℕ
  choice : Split.SectorChoice gates parents L d sign keep pool
  H : ℕ
  B : ℕ
  key : ℕ → ParentClass H B r
  ready : ∀ y ∈ keep, Ready (pool y) (2^(d+1)) y b (key y)
  classes : ((keep.image key).card : ℝ) ≤ bound

variable {gates Q : Finset ℕ} {parents : ℕ → Finset ℕ} {L r b H B : ℕ} {bound : ℝ}

namespace Grouping

variable (a : Grouping gates parents L r b bound) {y z p q : ℕ} {i j : Fin r}

/-- The candidate parents available to a gate in one specified slot. -/
def options (y : ℕ) (i : Fin r) : Finset ℕ :=
  (a.pool y).filter ((a.key y).slot i)

theorem sub (hy : y ∈ a.keep) (i : Fin r) : a.options y i ⊆ parents y :=
  (filter_subset _ _).trans (a.choice.restrict y hy)

theorem many (hy : y ∈ a.keep) (i : Fin r) : b ≤ (a.options y i).card :=
  (a.ready y hy).many i

theorem ordered (hy : y ∈ a.keep) (same : a.key y = a.key z) (hij : i < j)
    (hp : p ∈ a.options y i) (hq : q ∈ a.options z j) : p < q :=
  ParentClass.ordered (a.ready y hy).ordered hij (mem_filter.mp hp).2
    (by rw [same]; exact (mem_filter.mp hq).2)

theorem disjoint (hy : y ∈ a.keep) (hz : z ∈ a.keep)
    (same : a.key y = a.key z) (hne : i ≠ j) : Disjoint (a.options y i) (a.options z j) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  rcases lt_or_gt_of_ne hne with h | h
  · exact (lt_irrefl p) (a.ordered hy same h hp hq)
  · exact (lt_irrefl p) (a.ordered hz same.symm h hq hp)

theorem shared (hy : y ∈ a.keep) (hz : z ∈ a.keep) (same : a.key y = a.key z) :
    Split.sector a.d y = Split.sector a.d z :=
  (a.ready y hy).sector.symm.trans
    ((congrArg ParentClass.sector same).trans (a.ready z hz).sector)

theorem opposite (hy : y ∈ a.keep) (hp : p ∈ a.options y i) :
    Split.sector a.d p = Split.sector a.d y ∧ p / 2^a.d % 2 = (!a.sign).toNat :=
  ⟨a.choice.sector y hy p (mem_filter.mp hp).1, a.choice.opposite y hy p (mem_filter.mp hp).1⟩

/-- The entire new gate set is disjoint from all candidate parents. -/
theorem off (hy : y ∈ a.keep) (hp : p ∈ a.options y i) : p ∉ a.keep := by
  intro hz
  have h := (a.opposite hy hp).2.symm.trans (a.choice.side p hz)
  cases e : a.sign <;> simp [e] at h

theorem pool_card (root : ∀ y ∈ gates, parents y ⊆ Q) (hy : y ∈ a.keep) :
    (a.pool y).card ≤ Q.card :=
  card_le_card ((a.choice.restrict y hy).trans (root y (a.choice.sub hy)))

theorem options_card (root : ∀ y ∈ gates, parents y ⊆ Q) (hy : y ∈ a.keep) (i : Fin r) :
    (a.options y i).card ≤ Q.card :=
  card_le_card ((a.sub hy i).trans (root y (a.choice.sub hy)))

end Grouping

/-- A deterministic choice, with a numerical lower bound on parent counts
and one budget inequality for the number of classes. -/
theorem grouping (hL : 0 < L) (hH : 0 < H) (hB : 0 < B) (hr : 0 < r) (hb : 0 < b)
    (hG : ∀ y ∈ gates, y < 2^L) (hP : ∀ p ∈ Q, p < 2^L)
    (root : ∀ y ∈ gates, parents y ⊆ Q) (hne : ∀ y ∈ gates, y ∉ parents y)
    (size : ∀ p ∈ Q, p < B^H)
    (many : ∀ y ∈ gates, L * threshold r H B b < (parents y).card)
    (budget : (H : ℝ) * B^r * Q.card ≤ bound * b) :
    Nonempty (Grouping gates parents L r b bound) := by
  obtain ⟨d, sign, keep, pool, choice⟩ := Split.sectorChoice (parents := parents)
    hL hG (fun y hy p hp => hP p (root y hy hp)) hne
  have sub (y) (hy : y ∈ keep) : pool y ⊆ Q :=
    (choice.restrict y hy).trans (root y (choice.sub hy))
  have hm (y) (hy : y ∈ keep) : threshold r H B b < (pool y).card :=
    Nat.lt_of_mul_lt_mul_left ((many y (choice.sub hy)).trans_le (choice.retain _ hy))
  obtain ⟨key, ok, count⟩ := classify hH hB hr hb sub choice.sector
    (fun y hy p hp => size p (sub y hy hp)) hm
  refine ⟨⟨d, sign, keep, pool, choice, H, B, key, ok, ?_⟩⟩
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < b by exact_mod_cast hb)
  exact le_trans (by exact_mod_cast count) budget

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Uniform parameter choices for the ordered parent classes

For fixed arity `r`, the radix is a small positive power of the ambient
parameter `k`. Its tree has constant height. All bounds are uniform in
the size of the track and the exponent of the gate count.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Filter

/-- An arbitrary fixed cost is absorbed by any fixed positive power. -/
theorem eventually_power {δ : ℝ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c ≤ (k : ℝ)^δ :=
  tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop c))

/-- A uniform bound for the number of binary levels. -/
theorem eventually_log {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k^3 →
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^δ := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have small := (isLittleO_log_rpow_atTop hd).def
    (show 0 < log 2 / 12 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_power hd 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually small] with k h1 h4 low n hn
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hp : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
  change ‖log (k : ℝ)‖ ≤ log 2 / 12 * ‖(k : ℝ)^δ‖ at low
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hk),
    abs_of_nonneg (rpow_pos_of_pos hp _).le] at low
  by_cases h : n = 0
  · subst n
    simpa using (show 1 ≤ (k : ℝ)^δ by linarith)
  have size : (2 : ℝ)^(Nat.log 2 n) ≤ (k : ℝ)^3 := by
    exact_mod_cast (Nat.pow_log_le_self 2 h).trans hn
  have hh := log_le_log (by positivity : (0 : ℝ) < 2^(Nat.log 2 n)) size
  rw [log_pow, log_pow] at hh
  rw [Nat.cast_add_one]
  apply le_of_mul_le_mul_right _ l2
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_right h4 l2.le]

/-- A one-factor margin for rounding the larger power down. -/
theorem rpow_le_floor {x δ u v : ℝ} (hx : 1 ≤ x) (hd : 2 ≤ x^δ)
    (hu : 0 ≤ u) (huv : u + δ ≤ v) : x^u ≤ (⌊x^v⌋₊ : ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have h1 := one_le_rpow hx hu
  have h2 := rpow_le_rpow_of_exponent_le hx huv
  rw [rpow_add hp] at h2
  linarith [mul_le_mul_of_nonneg_left hd (rpow_pos_of_pos hp u).le,
    Nat.lt_floor_add_one (x^v)]

/-- Surviving arity in each of the selected intervals. -/
noncomputable def quota (k : ℕ) (η β : ℝ) : ℕ :=
  ⌊(k : ℝ)^(1 - 2*η - β - η/8 - η/10000)⌋₊

/-- Input degree before binary separation. -/
noncomputable def degree (k : ℕ) (η β : ℝ) : ℕ :=
  ⌊(k : ℝ)^(1 - 2*η - β - η/8)⌋₊

/-- Cost of rounding and all tree levels, specialized to a fixed height. -/
structure Scale (k r H B : ℕ) (η : ℝ) : Prop where
  large : 1 < (k : ℝ)
  height : 0 < H
  radix : 0 < B
  arity : 0 < r
  small : 0 < η
  tiny : η ≤ 1 / 10^8
  width : k^3 < B^H
  log : ∀ n : ℕ, n ≤ k^3 → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^(η/100000)
  tree : (((r+1)^H : ℕ) : ℝ) ≤ (k : ℝ)^(η/100000)
  height_le : (H : ℝ) ≤ (k : ℝ)^(η/100000)
  radix_le : (B : ℝ) ≤ (k : ℝ)^(η/100000)
  list_le : (B : ℝ)^r ≤ (k : ℝ)^(η/100000)
  two : 2 ≤ (k : ℝ)^(η/100000)

/-- Height depends on arity and the slack, never on the gate degree. -/
theorem eventually_scale {η : ℝ} (hη : 0 < η) (hs : η ≤ 1 / 10^8)
    {r : ℕ} (hr : 0 < r) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ B : ℕ, Scale k r H B η := by
  let u := η/100000
  let t := u / (r : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : 0 < t := div_pos hu hp
  have ht' : t * r = u := div_mul_cancel₀ _ hp.ne'
  have htu : t ≤ u := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (le_mul_of_one_le_right ht.le hr1).trans_eq ht'
  obtain ⟨H,hH⟩ := exists_nat_gt (3 / (t/2))
  have hpos : 0 < H := by
    have : (0 : ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast this
  have hheight : 3 < t/2 * (H : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < t/2)).mp hH
  refine ⟨H, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_log hu,
    eventually_power hu (((r+1)^H : ℕ) : ℝ), eventually_power hu H, eventually_power hu 2,
    eventually_power (show 0 < t/2 by positivity) 2] with k hk hl he hh h2 h2'
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  let B := ⌊(k : ℝ)^t⌋₊
  have hb : 0 < B := Nat.floor_pos.mpr (one_le_rpow hk1.le ht.le)
  have hbs : (B : ℝ) ≤ (k : ℝ)^t := Nat.floor_le (rpow_pos_of_pos hk0 _).le
  have hbl : (k : ℝ)^(t/2) ≤ B :=
    rpow_le_floor hk1.le h2' (by positivity) (by linarith)
  refine ⟨B, hk1, hpos, hb, hr, hη, hs, ?_, hl, he, hh,
    hbs.trans (rpow_le_rpow_of_exponent_le hk1.le htu), ?_, h2⟩
  · have he' : (k : ℝ)^3 < (B : ℝ)^H := by
      calc
        (k : ℝ)^3 = (k : ℝ)^(3 : ℝ) := by norm_num
        _ < (k : ℝ)^(t/2 * (H : ℝ)) := rpow_lt_rpow_of_exponent_lt hk1 hheight
        _ = ((k : ℝ)^(t/2))^H := rpow_mul_natCast hk0.le _ _
        _ ≤ _ := pow_le_pow_left₀ (rpow_pos_of_pos hk0 _).le hbl H
    exact_mod_cast he'
  · calc
      (B : ℝ)^r ≤ ((k : ℝ)^t)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) hbs r
      _ = (k : ℝ)^u := by rw [← rpow_mul_natCast hk0.le, ht']

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Uniform parent selection for the next generation

The degree exponent may vary with the generation. The loss in the
class bound always stays below `η/4`. In particular the two occurrences
of `2*η`, in the supplying population and in the degree, cancel.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Filter

variable {k n r H B : ℕ} {η β : ℝ}

namespace Scale

private theorem slack (s : Scale k r H B η) (hb : β ≤ 4/7) :
    0 ≤ 1 - 2*η - β - η/8 - η/10000 - η/100000 := by
  linarith [s.tiny]

theorem quota_lower (s : Scale k r H B η) (hb : β ≤ 4/7) :
    (k : ℝ)^(1 - 2*η - β - η/8 - η/10000 - η/100000) ≤ quota k η β :=
  rpow_le_floor s.large.le s.two (s.slack hb) (by linarith)

theorem quota_pos (s : Scale k r H B η) (hb : β ≤ 4/7) : 0 < quota k η β := by
  have hl := (rpow_pos_of_pos (zero_lt_one.trans s.large) _).trans_le (s.quota_lower hb)
  exact_mod_cast hl

/-- The threshold must be strictly below the retained degree even after
the preceding binary separation. -/
theorem enough (s : Scale k r H B η) (hn : n ≤ k^3) (hb : β ≤ 4/7) :
    (Nat.log 2 n + 1) * threshold r H B (quota k η β) < degree k η β := by
  let u : ℝ := 1 - 2*η - β - η/8
  let t : ℝ := η/100000
  let v := (k : ℝ)^t
  have hp := zero_lt_one.trans s.large
  have hv : 0 < v := rpow_pos_of_pos hp _
  have e : (quota k η β : ℝ) ≤ (k : ℝ)^(u - η/10000) :=
    Nat.floor_le (rpow_pos_of_pos hp _).le
  have f : (k : ℝ)^(u-t) ≤ degree k η β := by
    apply rpow_le_floor s.large.le s.two
    · unfold u t
      linarith [s.slack hb, s.small]
    · unfold u t
      linarith
  apply (Nat.cast_lt (α := ℝ)).mp
  unfold threshold
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ v * (v * (v * (k : ℝ)^(u - η/10000))) :=
      mul_le_mul (s.log n hn)
        (mul_le_mul s.tree (mul_le_mul s.radix_le e (Nat.cast_nonneg _) hv.le)
          (by positivity) hv.le) (by positivity) hv.le
    _ = (k : ℝ)^(t + (t + (t + (u - η/10000)))) := by
      unfold v
      rw [← rpow_add hp, ← rpow_add hp, ← rpow_add hp]
    _ < (k : ℝ)^(u-t) :=
      rpow_lt_rpow_of_exponent_lt s.large (by unfold t; linarith [s.small])
    _ ≤ _ := f

theorem budget (s : Scale k r H B η) (hb : β ≤ 4/7) {q : ℕ}
    (hq : (q : ℝ) ≤ (k : ℝ)^(1 - 2*η)) :
    (H : ℝ) * B^r * q ≤ (k : ℝ)^(β + η/4) * quota k η β := by
  have hp := zero_lt_one.trans s.large
  calc
    _ ≤ ((k : ℝ)^(η/100000) * (k : ℝ)^(η/100000)) * (k : ℝ)^(1-2*η) :=
      mul_le_mul (mul_le_mul s.height_le s.list_le (by positivity) (by positivity))
        hq (by positivity) (by positivity)
    _ ≤ (k : ℝ)^(β + η/4) * (k : ℝ)^(1 - 2*η - β - η/8 - η/10000 - η/100000) := by
      rw [← rpow_add hp, ← rpow_add hp, ← rpow_add hp]
      apply rpow_le_rpow_of_exponent_le s.large.le
      linarith [s.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.quota_lower hb) (rpow_pos_of_pos hp _).le

/-- The usable logarithmic loss for thinning the gate set. -/
theorem keep_lower (s : Scale k r H B η) (hn : n ≤ k^3)
    {gates : Finset ℕ} {parents : ℕ → Finset ℕ} {b : ℕ} {bound : ℝ}
    (a : Grouping gates parents (Nat.log 2 n + 1) r b bound) :
    (gates.card : ℝ) ≤ (k : ℝ)^(η/10000) * a.keep.card := by
  have hp := zero_lt_one.trans s.large
  calc
    _ ≤ (2 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) * a.keep.card := by
      exact_mod_cast a.choice.many
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans (mul_le_mul s.two (s.log n hn) (Nat.cast_nonneg _)
        (rpow_pos_of_pos hp _).le) ?_
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])

/-- Choose the sectors and common parent intervals of all surviving gates.
The coordinate cap `n` may be the order of the ambient graph. -/
theorem grouping (s : Scale k r H B η) (hn : n ≤ k^3) (hb : β ≤ 4/7)
    {gates Q : Finset ℕ} {parents : ℕ → Finset ℕ}
    (hG : ∀ y ∈ gates, y ≤ n) (hP : ∀ p ∈ Q, p ≤ n)
    (root : ∀ y ∈ gates, parents y ⊆ Q) (hne : ∀ y ∈ gates, y ∉ parents y)
    (many : ∀ y ∈ gates, degree k η β ≤ (parents y).card)
    (hq : (Q.card : ℝ) ≤ (k : ℝ)^(1 - 2*η)) :
    Nonempty (Grouping gates parents (Nat.log 2 n + 1) r (quota k η β)
      ((k : ℝ)^(β + η/4))) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  exact Parents.grouping (Nat.succ_pos _) s.height s.radix s.arity (s.quota_pos hb)
    (fun y hy => (hG y hy).trans_lt h) (fun p hp => (hP p hp).trans_lt h) root hne
    (fun p hp => ((hP p hp).trans hn).trans_lt s.width)
    (fun y hy => (s.enough hn hb).trans_le (many y hy)) (s.budget hb hq)

end Scale

/-- A single asymptotic threshold works for all generations at the
chosen fixed substitution arity. -/
theorem eventually_grouping (hη : 0 < η) (hs : η ≤ 1 / 10^8) (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k^3 → ∀ β : ℝ, β ≤ 4/7 →
      ∀ (gates Q : Finset ℕ) (parents : ℕ → Finset ℕ),
        (∀ y ∈ gates, y ≤ n) → (∀ p ∈ Q, p ≤ n) →
        (∀ y ∈ gates, parents y ⊆ Q) → (∀ y ∈ gates, y ∉ parents y) →
        (∀ y ∈ gates, degree k η β ≤ (parents y).card) →
        (Q.card : ℝ) ≤ (k : ℝ)^(1 - 2*η) →
        ∃ a : Grouping gates parents (Nat.log 2 n + 1) r (quota k η β)
          ((k : ℝ)^(β + η/4)), (gates.card : ℝ) ≤ (k : ℝ)^(η/10000) * a.keep.card := by
  obtain ⟨H, h⟩ := eventually_scale hη hs hr
  filter_upwards [h] with k hk n hn β hb gates Q parents hG hP root hne many hq
  obtain ⟨B, s⟩ := hk
  obtain ⟨a⟩ := s.grouping hn hb hG hP root hne many hq
  exact ⟨a, s.keep_lower hn a⟩

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Simultaneous parent sampling with a weighted reservation cost

Use the Bernoulli subset distribution from the physical sampling proof.
A small charge per selected label controls the total volume, including
the case where a few labels individually carry very large charges.
-/

namespace LargeTransversals.Upper.Search.Parents

open Real Finset Physical.Sampling

variable {V : Type*} [DecidableEq V] {W : Finset V} {ρ h : ℝ}

/-- A singleton exponential moment with parameter log 2 is the ordinary
inclusion probability plus one. -/
theorem mean_indicator {x : V} (hx : x ∈ W) (ρ : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * (if x ∈ U then 1 else 0) = ρ := by
  have hm := exponential_moment (singleton_subset_iff.mpr hx) ρ (log 2)
  have eq (U : Finset V) :
      exp (((U ∩ {x}).card : ℝ) * log 2) = 1 + if x ∈ U then 1 else 0 := by
    by_cases hx' : x ∈ U
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx'), card_singleton,
        Nat.cast_one, one_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [hx']
      norm_num
    · have he : U ∩ {x} = ∅ := by
        ext y
        by_cases e : y = x <;> simp [e, hx']
      simp [he, hx']
  simp only [eq, mul_add, mul_one, sum_add_distrib, total, card_singleton, pow_one,
    exp_log (by norm_num : (0 : ℝ) < 2)] at hm
  linarith

/-- Expected total charge under the subset distribution. -/
theorem mean_cost (W : Finset V) (ρ : ℝ) (f : V → ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * ∑ x ∈ U, f x = ρ * ∑ x ∈ W, f x := by
  calc
    _ = ∑ U ∈ W.powerset, ∑ x ∈ W,
        prob W ρ U * (if x ∈ U then 1 else 0) * f x := by
      refine sum_congr rfl fun U hu => ?_
      simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum, ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hu)]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x hx => by rw [← sum_mul, mean_indicator hx]

private theorem risk_sum (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12)) :
    ∑ U ∈ W.powerset, prob W ρ U * ∑ S ∈ F, risk ρ S U < 1/2 := by
  calc
    _ = ∑ S ∈ F, ∑ U ∈ W.powerset, prob W ρ U * risk ρ S U := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ F, 2 * exp (-(h / 12)) := by
      apply sum_le_sum
      intro S hs
      exact (mean_risk (sets S hs) lo hi).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [big S hs])) (by norm_num))
    _ = 2 * F.card / exp (h / 12) := by
      rw [sum_const, nsmul_eq_mul, exp_neg]
      ring
    _ < 1/2 := (div_lt_iff₀ (exp_pos _)).mpr (by linarith)

/-- All requested events hold and total charge is less than one. -/
theorem sample_charged (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12))
    (f : V → ℝ) (nonneg : ∀ x, 0 ≤ f x) (cost : ρ * ∑ x ∈ W, f x ≤ 1/2) :
    ∃ U ⊆ W, (∑ x ∈ U, f x) < 1 ∧
      ∀ S ∈ F, ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) := by
  obtain ⟨U, hu, good⟩ : ∃ U ∈ W.powerset,
      (∑ x ∈ U, f x) + (∑ S ∈ F, risk ρ S U) < 1 := by
    by_contra! bad
    have hle : 1 ≤ ∑ U ∈ W.powerset, prob W ρ U *
        ((∑ x ∈ U, f x) + (∑ S ∈ F, risk ρ S U)) := by
      calc
        1 = ∑ U ∈ W.powerset, prob W ρ U := (total W ρ).symm
        _ ≤ _ := sum_le_sum fun U hu =>
          le_mul_of_one_le_right (prob_nonneg lo hi W U) (bad U hu)
    simp only [mul_add, sum_add_distrib, mean_cost] at hle
    linarith [risk_sum F lo hi sets big few]
  refine ⟨U, mem_powerset.mp hu, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg (fun _ _ =>
      risk_nonneg _ _ _))) good
  · intro S hs
    have h1 : risk ρ S U < 1 := lt_of_le_of_lt
      ((single_le_sum (f := fun T => risk ρ T U) (fun _ _ => risk_nonneg _ _ _) hs).trans
        (le_add_of_nonneg_left (sum_nonneg (fun x _ => nonneg x)))) good
    exact (risk_safe h1).1

/-- Weighted variant with separate size and volume constraints. -/
theorem sample_weighted (F : Finset (Finset V)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (sets : ∀ S ∈ F, S ⊆ W) (big : ∀ S ∈ F, h ≤ ρ * S.card)
    (few : 4 * (F.card : ℝ) < exp (h / 12))
    (w : V → ℕ) {size volume : ℝ} (hs : 0 < size) (hv : 0 < volume)
    (sc : 4 * ρ * W.card ≤ size) (vc : 4 * ρ * (∑ x ∈ W, (w x : ℝ)) ≤ volume) :
    ∃ U ⊆ W, (U.card : ℝ) ≤ size ∧ (∑ x ∈ U, (w x : ℝ)) ≤ volume ∧
      ∀ S ∈ F, ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) := by
  let f (x : V) : ℝ := 1 / size + w x / volume
  have eq (U : Finset V) : ∑ x ∈ U, f x =
      (U.card : ℝ) / size + (∑ x ∈ U, (w x : ℝ)) / volume := by
    unfold f
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    simp only [div_eq_mul_inv, one_mul, ← sum_mul]
  have cost : ρ * ∑ x ∈ W, f x ≤ 1/2 := by
    rw [eq, mul_add, ← mul_div_assoc, ← mul_div_assoc]
    have a : ρ * W.card / size ≤ 1/4 := (div_le_iff₀ hs).mpr (by linarith)
    have b : ρ * (∑ x ∈ W, (w x : ℝ)) / volume ≤ 1/4 :=
      (div_le_iff₀ hv).mpr (by linarith)
    linarith
  obtain ⟨U, sub, ok, valid⟩ := sample_charged F lo hi sets big few f
    (by intro x; unfold f; positivity) cost
  rw [eq] at ok
  refine ⟨U, sub, ?_, ?_, valid⟩
  · exact (div_le_one hs).mp ((le_add_of_nonneg_right (by positivity)).trans ok.le)
  · exact (div_le_one hv).mp ((le_add_of_nonneg_left (by positivity)).trans ok.le)

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Reserving the supplying parents of a new generation

Thousands of labels may share a supplying parent. The random choice is
made once over the supplying set. Each ordered slot is a separate test.
The volume budget is charged once per chosen parent.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Real Filter

variable {k r H B n : ℕ} {η β a : ℝ} {gates Q : Finset ℕ} {parents : ℕ → Finset ℕ}

/-- The Bernoulli parameter is common to all slots and all gates. -/
noncomputable def rate (k : ℕ) (η β : ℝ) := (k : ℝ)^(β + 3*η - 1)

namespace Scale

variable (s : Scale k r H B η)
include s

theorem rate_pos (β : ℝ) : 0 < rate k η β :=
  rpow_pos_of_pos (zero_lt_one.trans s.large) _

theorem rate_le_one (hb : β ≤ 4/7) : rate k η β ≤ 1 := by
  unfold rate
  calc
    _ ≤ (k : ℝ)^(0 : ℝ) := rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.tiny])
    _ = _ := rpow_zero _

theorem incidence (hb : β ≤ 4/7) {m : ℕ} (hm : quota k η β ≤ m) :
    (k : ℝ)^(η/2) ≤ rate k η β * m := by
  have hp := zero_lt_one.trans s.large
  have h := (s.quota_lower hb).trans (Nat.cast_le.mpr hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (s.rate_pos β).le)
  unfold rate
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])

theorem logs_to_spare (hn : n ≤ k^3) :
    (((Nat.log 2 n + 1)^2 : ℕ) : ℝ) ≤ (k : ℝ)^(η/2) / 2 := by
  have hp := zero_lt_one.trans s.large
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [Nat.cast_pow, sq]
  calc
    _ ≤ ((k : ℝ)^(η/100000) * (k : ℝ)^(η/100000)) * (k : ℝ)^(η/100000) :=
      mul_le_mul (mul_le_mul (s.log n hn) (s.log n hn) (by positivity) (by positivity))
        s.two (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp, ← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le s.large.le (by linarith [s.small])

theorem sample_size (h20 : 20 ≤ (k : ℝ)^η) {m : ℕ}
    (hm : (m : ℝ) ≤ (k : ℝ)^(1-2*η)) :
    4 * rate k η β * m ≤ (k : ℝ)^(β+2*η) := by
  have hp := zero_lt_one.trans s.large
  calc
    _ ≤ (k : ℝ)^η * rate k η β * (k : ℝ)^(1-2*η) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (s.rate_pos β).le)
        hm (Nat.cast_nonneg _) (mul_nonneg (rpow_pos_of_pos hp _).le (s.rate_pos _).le)
    _ = _ := by
      unfold rate
      rw [← rpow_add hp, ← rpow_add hp]
      congr 1
      ring

theorem sample_volume (h20 : 20 ≤ (k : ℝ)^η) {m : ℝ}
    (hm : m ≤ 5 * (k : ℝ)^(2+a)) :
    4 * rate k η β * m ≤ (k : ℝ)^(1+a+β+4*η) := by
  have hp := zero_lt_one.trans s.large
  calc
    _ ≤ 4 * rate k η β * (5 * (k : ℝ)^(2+a)) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (s.rate_pos _).le)
    _ = 20 * (rate k η β * (k : ℝ)^(2+a)) := by ring
    _ ≤ (k : ℝ)^η * (rate k η β * (k : ℝ)^(2+a)) :=
      mul_le_mul_of_nonneg_right h20
        (mul_nonneg (s.rate_pos _).le (rpow_pos_of_pos hp _).le)
    _ = _ := by
      unfold rate
      rw [← rpow_add hp, ← rpow_add hp]
      congr 1
      ring

end Scale

/-- The subset of reserved parent labels and its two resource bounds. -/
structure Reserved {L b : ℕ} {bound : ℝ} (t : Grouping gates parents L r b bound)
    (Q : Finset ℕ) (w : ℕ → ℕ) (k : ℕ) (η β a : ℝ) where
  chosen : Finset ℕ
  sub : chosen ⊆ Q
  size : (chosen.card : ℝ) ≤ (k : ℝ)^(β + 2*η)
  volume : (∑ x ∈ chosen, (w x : ℝ)) ≤ (k : ℝ)^(1+a+β+4*η)
  many : ∀ y ∈ t.keep, ∀ i, (Nat.log 2 k + 1)^2 ≤ (chosen ∩ t.options y i).card

private theorem tests_bound {m : ℕ} (hk : 2 ≤ k) (hr : r ≤ k)
    (hm : m ≤ (k^3+1)*r) : 2*m ≤ k^15 := by
  have hp : 0 < k := by omega
  have hc : k^3 + 1 ≤ 2*k^3 := by
    have := Nat.pow_pos (n := 3) hp
    omega
  calc
    2*m ≤ 2*((2*k^3)*k) := Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul hc hr))
    _ = 2^2 * k^4 := by ring
    _ ≤ k^2 * k^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)
    _ = k^6 := (pow_add _ 2 4).symm
    _ ≤ k^15 := Nat.pow_le_pow_right hp (by decide)

/-- Given the numerical scale and a grouped family, reserve the parents
simultaneously for all gates. -/
theorem Scale.reserve (s : Scale k r H B η) (hk : 2 ≤ k) (hr : r ≤ k)
    (h20 : 20 ≤ (k : ℝ)^η)
    (ht : 2 * ((k : ℝ)^15 + 1) < exp ((k : ℝ)^(η/2) / 12))
    (hb : β ≤ 4/7) {L : ℕ} {bound : ℝ}
    (t : Grouping gates parents L r (quota k η β) bound)
    (hg : gates.card ≤ k^3 + 1)
    (root : ∀ y ∈ gates, parents y ⊆ Q)
    (hq : (Q.card : ℝ) ≤ (k : ℝ)^(1-2*η))
    (w : ℕ → ℕ) (hw : (∑ x ∈ Q, (w x : ℝ)) ≤ 5 * (k : ℝ)^(2+a)) :
    Nonempty (Reserved t Q w k η β a) := by
  let J := t.keep ×ˢ (univ : Finset (Fin r))
  let F := J.image (fun p => t.options p.1 p.2)
  have hF : F.card ≤ (k^3 + 1) * r := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((card_le_card t.choice.sub).trans hg)
  have few : 4 * (F.card : ℝ) < exp ((k : ℝ)^(η/2) / 12) := by
    have le : 2 * (F.card : ℝ) ≤ (k : ℝ)^15 := by
      exact_mod_cast tests_bound hk hr hF
    linarith
  have sets (S) (hs : S ∈ F) : S ⊆ Q := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    have hy := (mem_product.mp hp).1
    exact (t.sub hy _).trans (root p.1 (t.choice.sub hy))
  have big (S) (hs : S ∈ F) : (k : ℝ)^(η/2) ≤ rate k η β * S.card := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    exact s.incidence hb (t.many (mem_product.mp hp).1 _)
  have hp := zero_lt_one.trans s.large
  obtain ⟨U, sub, size, volume, many⟩ := sample_weighted F (s.rate_pos β).le
    (s.rate_le_one hb) sets big few w (rpow_pos_of_pos hp _) (rpow_pos_of_pos hp _)
    (s.sample_size h20 hq) (s.sample_volume h20 hw)
  refine ⟨⟨U, sub, size, volume, ?_⟩⟩
  intro y hy i
  have hS : t.options y i ∈ F :=
    mem_image.mpr ⟨(y,i), mem_product.mpr ⟨hy, mem_univ _⟩, rfl⟩
  have hk3 : k ≤ k^3 := by
    simpa using (Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 1 ≤ 3))
  exact (Nat.cast_le (α := ℝ)).mp
    ((s.logs_to_spare hk3).trans
      ((div_le_div_of_nonneg_right (big _ hS) (by norm_num)).trans (many _ hS)))

/-- The complete deterministic grouping and weighted reservation step.
The threshold is uniform even when the degree and volume exponents are
chosen after seeing the field. -/
theorem eventually_reserve (hη : 0 < η) (hs : η ≤ 1 / 10^8) (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k^3 → ∀ β : ℝ, β ≤ 4/7 →
      ∀ (gates Q : Finset ℕ) (parents : ℕ → Finset ℕ),
        (∀ y ∈ gates, y ≤ n) → (∀ p ∈ Q, p ≤ n) →
        (∀ y ∈ gates, parents y ⊆ Q) → (∀ y ∈ gates, y ∉ parents y) →
        (∀ y ∈ gates, degree k η β ≤ (parents y).card) →
        (Q.card : ℝ) ≤ (k : ℝ)^(1 - 2*η) →
        ∀ (a : ℝ) (w : ℕ → ℕ), (∑ x ∈ Q, (w x : ℝ)) ≤ 5 * (k : ℝ)^(2+a) →
        ∃ t : Grouping gates parents (Nat.log 2 n + 1) r (quota k η β)
          ((k : ℝ)^(β + η/4)),
          (gates.card : ℝ) ≤ (k : ℝ)^(η/10000) * t.keep.card ∧
          Nonempty (Reserved t Q w k η β a) := by
  obtain ⟨H, h⟩ := eventually_scale hη hs hr
  obtain ⟨k₀, hk₀⟩ := Physical.Sampling.polynomial_tests η hη
  filter_upwards [h, eventually_ge_atTop k₀, eventually_ge_atTop r,
    eventually_power hη 20] with k hk h0 hrk h20 n hn β hb gates Q parents
      hG hP root hne many hq a w hw
  obtain ⟨B, s⟩ := hk
  obtain ⟨t⟩ := s.grouping hn hb hG hP root hne many hq
  obtain ⟨hk2, _, ht⟩ := hk₀ k h0
  have ng : gates.card ≤ k^3 + 1 := by
    have incl : gates ⊆ range (k^3+1) := fun y hy =>
      mem_range.mpr (Nat.lt_succ_of_le ((hG y hy).trans hn))
    simpa only [card_range] using card_le_card incl
  exact ⟨t, s.keep_lower hn t, s.reserve hk2 hrk h20 ht hb t ng root hq w hw⟩

end LargeTransversals.Upper.Search.Parents

end

section

/-!
# Retaining ordered alternatives and selecting a common class

An arbitrary further restriction of the gate set preserves the parent
lists. The later choice of one class only uses its density, and takes
place after discarding candidates that meet reservations.
-/

namespace LargeTransversals.Upper.Search.Parents

open Finset Real

variable {k r L b m : ℕ} {η β a bound : ℝ} {gates Q D : Finset ℕ}
  {parents : ℕ → Finset ℕ} {w : ℕ → ℕ} {t : Grouping gates parents L r b bound}

/-- The first `m` elements of an ordered finite set. -/
theorem exact_subset {S : Finset ℕ} (hm : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m := by
  let f (i : Fin m) := S.orderEmbOfFin rfl (i.castLE hm)
  have hf : StrictMono f := fun _ _ hij => (S.orderEmbOfFin rfl).strictMono hij
  refine ⟨univ.image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact S.orderEmbOfFin_mem rfl _
  · rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]

/-- The common order of the options is asserted only for gates whose
signatures agree. The entire pool is fixed before a class is chosen. -/
structure Lists {t : Grouping gates parents L r b bound}
    (u : Reserved t Q w k η β a) (m : ℕ) where
  options : Fin r → ℕ → Finset ℕ
  supplies : ∀ i y, y ∈ t.keep → options i y ⊆ u.chosen
  chosen : ∀ i y, y ∈ t.keep → options i y ⊆ t.options y i
  number : ∀ i y, y ∈ t.keep → (options i y).card = m

theorem Lists.source {u : Reserved t Q w k η β a} (p : Lists u m)
    (i : Fin r) (y : ℕ) (hy : y ∈ t.keep) : p.options i y ⊆ parents y :=
  (p.chosen i y hy).trans (t.sub hy i)

theorem Lists.pool {u : Reserved t Q w k η β a} (p : Lists u m)
    (i : Fin r) (y : ℕ) (hy : y ∈ t.keep) : p.options i y ⊆ t.pool y :=
  (p.chosen i y hy).trans (filter_subset _ _)

theorem Lists.ordered {u : Reserved t Q w k η β a} (p : Lists u m)
    (sub : D ⊆ t.keep) (same : ∀ y ∈ D, ∀ z ∈ D, t.key y = t.key z) :
    ∀ i j, i < j → ∀ y ∈ D, ∀ z ∈ D,
      ∀ v ∈ p.options i y, ∀ q ∈ p.options j z, v < q := by
  intro i j ij y hy z hz v hv q hq
  exact t.ordered (sub hy) (same y hy z hz) ij
    (p.chosen i y (sub hy) hv) (p.chosen j z (sub hz) hq)

theorem Reserved.trim (u : Reserved t Q w k η β a)
    (hm : m ≤ (Nat.log 2 k + 1)^2) : Nonempty (Lists u m) := by
  have one (i : Fin r) (y : ℕ) (hy : y ∈ t.keep) :=
    exact_subset (hm.trans (u.many y hy i))
  choose! opt sub num using one
  exact ⟨⟨opt,
    fun i y hy _ hp => (mem_inter.mp (sub i y hy hp)).1,
    fun i y hy _ hp => (mem_inter.mp (sub i y hy hp)).2, num⟩⟩

/-- All sampled parents of a gate, retaining just the candidates suitable
for the geometric part of the search. -/
theorem Reserved.many_pool (u : Reserved t Q w k η β a)
    (hr : 0 < r) (y : ℕ) (hy : y ∈ t.keep) :
    (Nat.log 2 k + 1)^2 ≤ (u.chosen ∩ t.pool y).card := by
  refine (u.many y hy ⟨0,hr⟩).trans (card_le_card ?_)
  intro p hp
  exact mem_inter.mpr ⟨(mem_inter.mp hp).1, (mem_filter.mp (mem_inter.mp hp).2).1⟩

theorem Grouping.one_class (t : Grouping gates parents L r b bound)
    (sub : D ⊆ t.keep) (pos : D.Nonempty) (hm : bound * m ≤ (D.card : ℝ)) :
    ∃ E ⊆ D, E.card = m ∧ ∀ y ∈ E, ∀ z ∈ E, t.key y = t.key z := by
  have hcard : (D.image t.key).card * m ≤ D.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (image_mono t.key sub))).trans t.classes)
      (Nat.cast_nonneg _)).trans hm
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := t.key) (fun _ hy => mem_image_of_mem _ hy) (pos.image _) hcard
  obtain ⟨E, he, size⟩ := exact_subset hc
  exact ⟨E, he.trans (filter_subset _ _), size,
    fun _ hy _ hz => (mem_filter.mp (he hy)).2.trans (mem_filter.mp (he hz)).2.symm⟩

/-- Numerical specialization to the size of a supplying class. -/
theorem Grouping.supplying (t : Grouping gates parents L r b ((k : ℝ)^(β+η/4)))
    (hk : 1 ≤ (k : ℝ)) (sub : D ⊆ t.keep)
    (many : (k : ℝ)^(1 + β - 7*η/4) ≤ (D.card : ℝ)) :
    ∃ E ⊆ D, E.card = ⌊(k : ℝ)^(1 - 2*η)⌋₊ ∧
      ∀ y ∈ E, ∀ z ∈ E, t.key y = t.key z := by
  have hp := zero_lt_one.trans_le hk
  have pos : D.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp
    ((rpow_pos_of_pos hp _).trans_le many))
  apply t.one_class sub pos
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (rpow_pos_of_pos hp _).le)
    (rpow_pos_of_pos hp _).le) ?_
  rw [← rpow_add hp, show β + η/4 + (1 - 2*η) = 1 + β - 7*η/4 by ring]
  exact many

end LargeTransversals.Upper.Search.Parents

end
