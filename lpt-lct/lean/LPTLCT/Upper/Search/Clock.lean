module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Std
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Find

@[expose] public section

section

/-!
# Total waiting time among recorded points

Discrete version of the waiting lemma. Subtract the smallest coordinate
so that all recorded points lie in [0,a]. The upper bound works for any
function W satisfying the horizon and the two-point upper bounds.
No graph assumptions enter. All times in the two applications are integers.
-/
namespace LargeTransversals.Upper.Waiting
open Finset
abbrev Event := Σ _ : ℕ, ℕ
variable {S : Finset ℕ} {t W : ℕ → ℕ} {a T b : ℕ} {q p : Event}

def Wait (S : Finset ℕ) (t W : ℕ → ℕ) (q : Event) : Prop :=
  q.1 ∈ S ∧ t q.1 ≤ q.2 ∧ q.2 < W q.1

def Control (S : Finset ℕ) (t W : ℕ → ℕ) : Prop :=
  ∀ x ∈ S, ∀ l ∈ S, ∀ r ∈ S, l < x → x < r →
    W x ≤ max (t l) (t r) + (r-l)

/-- The two neighboring positions already present and the width scale. -/
structure Gap (S : Finset ℕ) (t : ℕ → ℕ) (q : Event) (b l r : ℕ) : Prop where
  left : l ∈ S
  right : r ∈ S
  earlyL : t l ≤ q.2
  earlyR : t r ≤ q.2
  lx : l < q.1
  xr : q.1 < r
  small : b ≤ r - l
  large : r - l < 2*b
  nearL : ∀ y ∈ S, t y ≤ q.2 → y < q.1 → y ≤ l
  nearR : ∀ y ∈ S, t y ≤ q.2 → q.1 < y → r ≤ y

def Side (q : Event) (z : ℕ) : ℕ := if q.1 ≤ z then 0 else 1

theorem residue {u v m : ℕ} (h : u ≤ v) (h' : v < u+m)
    (e : u % m = v % m) : u = v := by
  have a := Nat.mod_add_div u m
  have b := Nat.mod_add_div v m
  by_cases H : u / m = v / m
  · rw [H] at a
    omega
  · have k : u/m + 1 ≤ v/m := by
      have := Nat.div_le_div_right (c := m) h
      omega
    have := Nat.mul_le_mul_left m k
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- Two waiting events charging the same unit-length slot from the same
side are less than 2b time units apart. Equal times force equal positions. -/
theorem ordered {l r l' r' z : ℕ}
    (hw : Control S t W) (wq : Wait S t W q) (wp : Wait S t W p)
    (g : Gap S t q b l r) (g' : Gap S t p b l' r')
    (zq : l ≤ z ∧ z < r) (zp : l' ≤ z ∧ z < r')
    (side : Side q z = Side p z) (ord : q.2 ≤ p.2) :
    p.2 < q.2 + 2*b ∧ (q.2 = p.2 → q.1 = p.1) := by
  obtain ⟨hq, eq, fq⟩ := wq
  obtain ⟨hp, ep, fp⟩ := wp
  have lq := g.lx
  have rq := g.xr
  have H : l < p.1 ∧ p.1 < r := by
    by_cases H : l < p.1 ∧ p.1 < r
    · exact H
    exfalso
    have A := g'.nearL _ hq (eq.trans ord)
    have B := g'.nearR _ hq (eq.trans ord)
    unfold Side at side
    split_ifs at side <;> omega
  have cost := hw _ hp _ g.left _ g.right H.1 H.2
  have a := g.earlyL
  have c := g.earlyR
  have b' := g.large
  refine ⟨by omega, ?_⟩
  intro same
  have A := g.nearL _ hp (ep.trans_eq same.symm)
  have B := g.nearR _ hp (ep.trans_eq same.symm)
  omega

theorem block_count (P : Finset Event) (hb : 0 < b)
    (bd : ∀ x ∈ S, x ≤ a) (hw : Control S t W)
    (wait : ∀ q ∈ P, Wait S t W q)
    (gaps : ∀ q ∈ P, ∃ lr : ℕ × ℕ, Gap S t q b lr.1 lr.2) :
    P.card ≤ 4*a := by
  classical
  choose! ends he using gaps
  let encode (p : Event × ℕ) : ℕ × ℕ × ℕ :=
    let z := (ends p.1).1 + p.2
    (z, Side p.1 z, p.1.2 % (2*b))
  have slots : ∀ q ∈ P, ∀ j ∈ range b,
      (ends q).1 ≤ (ends q).1 + j ∧ (ends q).1 + j < (ends q).2 := by
    intro q hq j hj
    have v := (he q hq).small
    have := mem_range.mp hj
    omega
  have uniq : ∀ p ∈ P ×ˢ range b, ∀ q ∈ P ×ˢ range b,
      p.1.2 ≤ q.1.2 → encode p = encode q → p = q := by
    rintro ⟨p,i⟩ hp ⟨q,j⟩ hq ord enc
    obtain ⟨hp, hi⟩ := mem_product.mp hp
    obtain ⟨hq, hj⟩ := mem_product.mp hq
    simp only [encode, Prod.mk.injEq] at enc
    obtain ⟨same,side,mod⟩ := enc
    have sq := slots q hq j hj
    rw [← same] at sq side
    have H := ordered hw (wait p hp) (wait q hq) (he p hp)
      (he q hq) (slots p hp i hi) sq side ord
    have time := residue ord H.1 mod
    have hpq : p = q := by
      have point := H.2 time
      cases p
      cases q
      simp only at time point
      congr
    subst q
    simp only [Prod.mk.injEq, true_and]
    omega
  have C : (P ×ˢ range b).card ≤ (range a ×ˢ range 2 ×ˢ range (2*b)).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨q,i⟩ h
      obtain ⟨hq,hi⟩ := mem_product.mp h
      have hl := slots q hq i hi
      have hr := bd _ (he q hq).right
      simp only [encode,mem_coe,mem_product,mem_range]
      refine ⟨by omega, ?_, Nat.mod_lt _ (by omega)⟩
      unfold Side
      split <;> decide
    · intro p hp q hq H
      rcases le_total p.1.2 q.1.2 with ord | ord
      · exact uniq p hp q hq ord H
      · exact (uniq q hq p hp ord H.symm).symm
  simp only [card_product,card_range] at C
  apply Nat.le_of_mul_le_mul_right _ hb
  exact C.trans_eq (by ring)

def First (S : Finset ℕ) (t : ℕ → ℕ) (q : Event) : Prop :=
    ∀ y ∈ S, t y ≤ q.2 → q.1 ≤ y
def Last (S : Finset ℕ) (t : ℕ → ℕ) (q : Event) : Prop :=
    ∀ y ∈ S, t y ≤ q.2 → y ≤ q.1

theorem find_gap (bd : ∀ x ∈ S, x ≤ a)
    (hf : ¬ First S t q) (hl : ¬ Last S t q) :
    ∃ i ∈ range (Nat.log 2 a + 1), ∃ lr : ℕ × ℕ, Gap S t q (2^i) lr.1 lr.2 := by
  let A := S.filter (fun x => t x ≤ q.2 ∧ x < q.1)
  let B := S.filter (fun x => t x ≤ q.2 ∧ q.1 < x)
  have An : A.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply hf
    intro y hy et
    by_cases hh : q.1 ≤ y
    · exact hh
    · exact False.elim (no ⟨y, mem_filter.mpr ⟨hy,et,by omega⟩⟩)
  have Bn : B.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply hl
    intro y hy et
    by_cases hh : y ≤ q.1
    · exact hh
    · exact False.elim (no ⟨y, mem_filter.mpr ⟨hy,et,by omega⟩⟩)
  let l := A.max' An
  let r := B.min' Bn
  have ha : l ∈ A := max'_mem A An
  have hb : r ∈ B := min'_mem B Bn
  obtain ⟨ls, etl, lx⟩ := mem_filter.mp ha
  obtain ⟨rs, etr, xr⟩ := mem_filter.mp hb
  have le : r-l ≤ a := (Nat.sub_le r l).trans (bd r rs)
  refine ⟨Nat.log 2 (r-l), mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right le)), (l,r), ?_⟩
  refine ⟨ls,rs,etl,etr,lx,xr,Nat.pow_log_le_self _ (by dsimp; omega),?_,?_,?_⟩
  · have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) (r-l)
    rw [Nat.pow_succ, Nat.mul_comm] at h
    exact h
  · intro y hy ht hc
    exact le_max' A y (mem_filter.mpr ⟨hy,ht,hc⟩)
  · intro y hy ht hc
    exact min'_le B y (mem_filter.mpr ⟨hy,ht,hc⟩)

theorem total_wait (bd : ∀ x ∈ S, x ≤ a) (hw : Control S t W)
    (hT : ∀ x ∈ S, W x ≤ T) :
    ∑ x ∈ S, (W x - t x) ≤ 2*T + (Nat.log 2 a + 1) * (4*a) := by
  classical
  let P : Finset Event := S.sigma (fun x => Ico (t x) (W x))
  have count : P.card = ∑ x ∈ S, (W x - t x) := by
    unfold P
    rw [card_sigma]
    simp only [Nat.card_Ico]
  rw [← count]
  have wait : ∀ q ∈ P, Wait S t W q := by
    intro q h
    have h1 := mem_sigma.mp h
    exact ⟨h1.1,mem_Ico.mp h1.2⟩
  let L := P.filter (First S t)
  let R := P.filter (Last S t)
  let G := fun i : ℕ => P.filter fun q => ∃ lr : ℕ × ℕ, Gap S t q (2^i) lr.1 lr.2
  let D := range (Nat.log 2 a + 1)
  have cover : P ⊆ (L ∪ R) ∪ D.biUnion G := by
    intro q hq
    by_cases fi : First S t q
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,fi⟩))
    by_cases la : Last S t q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,la⟩))
    obtain ⟨i,hi,hg⟩ := find_gap bd fi la
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hq,hg⟩⟩)
  have time : ∀ q ∈ P, q.2 ∈ range T := by
    intro q hq
    exact mem_range.mpr (lt_of_lt_of_le (wait q hq).2.2 (hT q.1 (wait q hq).1))
  have uniq : ∀ (q p : Event), q.1 = p.1 → q.2 = p.2 → q = p := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h1 h2
    simp only at h1 h2
    congr
  have lc : L.card ≤ T := by
    have : L.card ≤ (range T).card := by
      apply card_le_card_of_injOn (fun q => q.2)
      · exact fun q hq => time _ (mem_filter.mp hq).1
      · intro q hq p hp ht
        change q.2 = p.2 at ht
        obtain ⟨qP, fq⟩ := mem_filter.mp hq
        obtain ⟨pP, fp⟩ := mem_filter.mp hp
        apply uniq _ _ _ ht
        exact le_antisymm (fq _ (wait p pP).1 ((wait p pP).2.1.trans_eq ht.symm))
          (fp _ (wait q qP).1 ((wait q qP).2.1.trans_eq ht))
    simpa using this
  have rc : R.card ≤ T := by
    have : R.card ≤ (range T).card := by
      apply card_le_card_of_injOn (fun q => q.2)
      · exact fun q hq => time _ (mem_filter.mp hq).1
      · intro q hq p hp ht
        change q.2 = p.2 at ht
        obtain ⟨qP, fq⟩ := mem_filter.mp hq
        obtain ⟨pP, fp⟩ := mem_filter.mp hp
        apply uniq _ _ _ ht
        exact le_antisymm (fp _ (wait q qP).1 ((wait q qP).2.1.trans_eq ht))
          (fq _ (wait p pP).1 ((wait p pP).2.1.trans_eq ht.symm))
    simpa using this
  have blocks : (D.biUnion G).card ≤ (Nat.log 2 a + 1) * (4*a) := by
    calc
      _ ≤ ∑ i ∈ D, (G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ D, 4*a := by
        apply Finset.sum_le_sum
        intro i _
        exact block_count (G i) (b:=2^i) (Nat.pow_pos (by decide)) bd hw
          (fun q hq => wait q (mem_filter.mp hq).1)
          (fun _ hq => (mem_filter.mp hq).2)
      _ = _ := by simp [D]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (by omega)) blocks))

end LargeTransversals.Upper.Waiting

end

section

/-!
# Backward cuts in an interval

A local result used for the reversal rule. Coordinates and times are integers.
R marks recorded positions of a single color in one block. No interval length,
number of records, or time bound is fixed. Only the value of t at a recorded
position matters. The first pivot can be unrecorded.

-/

namespace LargeTransversals.Upper.BackwardCut
abbrev Records := Int → Prop
abbrev Times := Int → Int

variable {R : Records} {t : Times}
variable {x e d l r y w d' : Int}

/-- The weak pair allowed when playing a move backwards. -/
def Bracket (R : Records) (t : Times) (x d l r : Int) : Prop :=
  R l ∧ R r ∧ l ≤ x ∧ x ≤ r ∧ max (t l) (t r) + (r - l) ≤ d

/-- e is on a specified side of x. The opposite witness may be x itself. -/
def Eligible (R : Records) (t : Times) (x d e : Int) : Prop :=
  (x < e ∧ ∃ l, Bracket R t x d l e) ∨
  (e < x ∧ ∃ r, Bracket R t x d e r)

def SameSide (x e w : Int) : Prop := (x < e ∧ x < w) ∨ (e < x ∧ w < x)

/-- Among eligible witnesses on its side, e arrives as early as possible. -/
def Chosen (R : Records) (t : Times) (x d e : Int) : Prop :=
  Eligible R t x d e ∧
  ∀ w, SameSide x e w → Eligible R t x d w → t e ≤ t w

theorem both_available (h : Bracket R t x d l r) (hl : l < x) (hr : x < r) :
    Eligible R t x d l ∧ Eligible R t x d r :=
  ⟨Or.inr ⟨hl, r, h⟩, Or.inl ⟨hr, l, h⟩⟩

theorem paid (h : Eligible R t x d e) :
    R e ∧ t e + max (x-e) (e-x) ≤ d ∧ t e < d := by
  rcases h with ⟨_, l, hl, he, _, _, _⟩ | ⟨_, r, he, hr, _, _, _⟩ <;>
    exact ⟨he, by omega⟩

/-- The open interval removed by the first cut contains no earlier record. -/
theorem no_earlier_inside (first : Chosen R t x d e)
    (hw : R w) (early : t w < t e) :
    w ≤ min x e ∨ max x e ≤ w := by
  rcases first with ⟨h, opt⟩
  apply Classical.byContradiction
  intro bad
  have S : SameSide x e w := by unfold SameSide; omega
  have E : Eligible R t x d w := by
    rcases h with ⟨hxe, l, hl, he, hlx, hxr, budget⟩ |
                  ⟨hex, r, he, hr, hlx, hxr, budget⟩
    · exact Or.inl ⟨by omega, l, hl, hw, hlx, by omega, by omega⟩
    · exact Or.inr ⟨by omega, r, hw, hr, by omega, hxr, by omega⟩
  exact (Int.not_le_of_gt early) (opt w S E)

/-- If a later bracket covered the old cut, it would improve the old choice.
The weak inequalities at the opposite endpoint are crucial here. -/
theorem no_cover (first : Chosen R t x d e) (late : d' < t e)
    (pair : Bracket R t y d' l r)
    (left : l ≤ min x e) (right : max x e ≤ r) : False := by
  have htime := (paid first.1).2.2
  rcases pair with ⟨hl, hr, _, _, hb⟩
  have le : Bracket R t x d l r := ⟨hl, hr, by omega, by omega, by omega⟩
  rcases first with ⟨⟨hxe, _⟩ | ⟨hex, _⟩, opt⟩
  · have hs : SameSide x e r := Or.inl ⟨hxe, by omega⟩
    have h := opt r hs (Or.inl ⟨by omega, l, le⟩)
    omega
  · have hs : SameSide x e l := Or.inr ⟨hex, by omega⟩
    have h := opt l hs (Or.inr ⟨by omega, r, le⟩)
    omega

/-- Uniform non-overlap for *both* choices at the later pivot, allowing ties.
A later guard can equal x. The later pivot y is a strictly different record. -/
theorem intact (first : Chosen R t x d e) (diff : y ≠ x)
    (record : R y) (start : t y ≤ d') (late : d' < t e)
    (second : Eligible R t y d' w) :
    (y < min x e ∨ max x e < y) ∧
    (max y w ≤ min x e ∨ max x e ≤ min y w) := by
  have hy := no_earlier_inside first record (by omega)
  have hw := no_earlier_inside first (paid second).1 (by
    have hu := (paid second).2.2
    omega)
  have ey : y ≠ e := by
    intro h
    subst y
    omega
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro overlap
  rcases second with ⟨_, l, h⟩ | ⟨_, r, h⟩
  · have hl := h.2.2.1
    exact no_cover first late h (by omega) (by omega)
  · have hr := h.2.2.2.1
    exact no_cover first late h (by omega) (by omega)

end LargeTransversals.Upper.BackwardCut

end

section

/-!
# Earliest guards in a finite slot

The parameter `d` is the departure time, one less than the strict budget.
Only one side is prescribed. The other end of a witness may equal its pivot.
In particular the pivot itself need not have a tag in the initial step.
-/

namespace LargeTransversals.Upper.Clock

open Finset

variable {R : Finset ℕ} {t : ℕ → ℕ}
variable {x e d l r y w d' : ℕ}

/-- The weak pair allowed when playing a move backwards. -/
def Bracket (R : Finset ℕ) (t : ℕ → ℕ) (x d l r : ℕ) : Prop :=
  l ∈ R ∧ r ∈ R ∧ l ≤ x ∧ x ≤ r ∧ max (t l) (t r) + (r - l) ≤ d

/-- e is on a specified side of x. The opposite witness may be x itself. -/
def Eligible (R : Finset ℕ) (t : ℕ → ℕ) (x d e : ℕ) : Prop :=
  (x < e ∧ ∃ l, Bracket R t x d l e) ∨
  (e < x ∧ ∃ r, Bracket R t x d e r)

def SameSide (x e w : ℕ) : Prop := (x < e ∧ x < w) ∨ (e < x ∧ w < x)

/-- Among eligible witnesses on its side, e arrives as early as possible. -/
def Chosen (R : Finset ℕ) (t : ℕ → ℕ) (x d e : ℕ) : Prop :=
  Eligible R t x d e ∧
  ∀ w, SameSide x e w → Eligible R t x d w → t e ≤ t w

theorem both_available (h : Bracket R t x d l r) (hl : l < x) (hr : x < r) :
    Eligible R t x d l ∧ Eligible R t x d r :=
  ⟨Or.inr ⟨hl, r, h⟩, Or.inl ⟨hr, l, h⟩⟩

theorem paid (h : Eligible R t x d e) :
    e ∈ R ∧ t e + Nat.dist x e ≤ d ∧ t e < d := by
  unfold Nat.dist
  rcases h with ⟨_, l, hl, he, _, _, _⟩ | ⟨_, r, he, hr, _, _, _⟩ <;>
    exact ⟨he, by omega⟩

/-- The open interval removed by the first cut contains no earlier record. -/
theorem no_earlier_inside (first : Chosen R t x d e)
    (hw : w ∈ R) (early : t w < t e) :
    w ≤ min x e ∨ max x e ≤ w := by
  rcases first with ⟨h, opt⟩
  apply Classical.byContradiction
  intro bad
  have S : SameSide x e w := by unfold SameSide; omega
  have E : Eligible R t x d w := by
    rcases h with ⟨hxe, l, hl, he, hlx, hxr, budget⟩ |
                  ⟨hex, r, he, hr, hlx, hxr, budget⟩
    · exact Or.inl ⟨by omega, l, hl, hw, hlx, by omega, by omega⟩
    · exact Or.inr ⟨by omega, r, hw, hr, by omega, hxr, by omega⟩
  exact (Nat.not_le_of_gt early) (opt w S E)

/-- If a later bracket covered the old cut, it would improve the old choice.
The weak inequalities at the opposite endpoint are crucial here. -/
theorem no_cover (first : Chosen R t x d e) (late : d' < t e)
    (pair : Bracket R t y d' l r)
    (left : l ≤ min x e) (right : max x e ≤ r) : False := by
  have htime := (paid first.1).2.2
  rcases pair with ⟨hl, hr, _, _, hb⟩
  have le : Bracket R t x d l r := ⟨hl, hr, by omega, by omega, by omega⟩
  rcases first with ⟨⟨hxe, _⟩ | ⟨hex, _⟩, opt⟩
  · have hs : SameSide x e r := Or.inl ⟨hxe, by omega⟩
    have h := opt r hs (Or.inl ⟨by omega, l, le⟩)
    omega
  · have hs : SameSide x e l := Or.inr ⟨hex, by omega⟩
    have h := opt l hs (Or.inr ⟨by omega, r, le⟩)
    omega

/-- Uniform non-overlap for *both* choices at the later pivot, allowing ties.
A later guard can equal x. The later pivot y is a strictly different record. -/
theorem intact (first : Chosen R t x d e) (diff : y ≠ x)
    (record : y ∈ R) (start : t y ≤ d') (late : d' < t e)
    (second : Eligible R t y d' w) :
    (y < min x e ∨ max x e < y) ∧
    (max y w ≤ min x e ∨ max x e ≤ min y w) := by
  have hy := no_earlier_inside first record (by omega)
  have hw := no_earlier_inside first (paid second).1 (by
    have hu := (paid second).2.2
    omega)
  have ey : y ≠ e := by
    intro h
    subst y
    omega
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro overlap
  rcases second with ⟨_, l, h⟩ | ⟨_, r, h⟩
  · have hl := h.2.2.1
    exact no_cover first late h (by omega) (by omega)
  · have hr := h.2.2.2.1
    exact no_cover first late h (by omega) (by omega)

/-- Strict readiness at the departure time. -/
def Ready (R : Finset ℕ) (t : ℕ → ℕ) (x d : ℕ) : Prop :=
  ∃ l ∈ R, ∃ r ∈ R, l < x ∧ x < r ∧ max (t l) (t r) + (r-l) ≤ d

/-- A strict witness permits earliest-time guards in both directions.
The guards can be used independently of the witness and of one another. -/
theorem choose_both (h : Ready R t x d) :
    (∃ a, a < x ∧ Chosen R t x d a) ∧ (∃ b, x < b ∧ Chosen R t x d b) := by
  classical
  obtain ⟨l,hl,r,hr,hlx,hxr,hc⟩ := h
  obtain ⟨le,re⟩ := both_available (R:=R) (t:=t) (d:=d) ⟨hl,hr,hlx.le,hxr.le,hc⟩ hlx hxr
  constructor
  · let L := R.filter fun a => a < x ∧ Eligible R t x d a
    obtain ⟨a,ha,amin⟩ := L.exists_min_image t ⟨l,mem_filter.mpr ⟨hl,hlx,le⟩⟩
    obtain ⟨_,ax,ae⟩ := mem_filter.mp ha
    refine ⟨a,ax,ae,?_⟩
    intro w hw he
    exact amin w (mem_filter.mpr ⟨(paid he).1,by unfold SameSide at hw; omega,he⟩)
  · let U := R.filter fun b => x < b ∧ Eligible R t x d b
    obtain ⟨b,hb,bmin⟩ := U.exists_min_image t ⟨r,mem_filter.mpr ⟨hr,hxr,re⟩⟩
    obtain ⟨_,xb,be⟩ := mem_filter.mp hb
    refine ⟨b,xb,be,?_⟩
    intro w hw he
    exact bmin w (mem_filter.mpr ⟨(paid he).1,by unfold SameSide at hw; omega,he⟩)

/-- A clock step pays link charge and gap length simultaneously. -/
theorem telescope {c u : ℕ} (h : Chosen R t x d e) (hc : d + c ≤ u) :
    t e + Nat.dist x e + c ≤ u :=
  (Nat.add_le_add_right (paid h.1).2.1 c).trans hc

end LargeTransversals.Upper.Clock

end

section

/-!
# Waiting bounds with absolute coordinates

A block can start anywhere on the rail. The numerical bound depends only
on the distance between the extreme tags. Different blocks may have
different clocks and different widths.
-/

namespace LargeTransversals.Upper.Waiting

open Finset

variable {S : Finset ℕ} {t W : ℕ → ℕ} {a T b : ℕ}

/-- Translation of the waiting estimate to a block `[b,b+a]`. -/
theorem total_wait_on (bd : ∀ x ∈ S, b ≤ x ∧ x ≤ b+a) (hw : Control S t W)
    (hT : ∀ x ∈ S, W x ≤ T) :
    ∑ x ∈ S, (W x - t x) ≤ 2*T + (Nat.log 2 a + 1) * (4*a) := by
  let shift := fun x : ℕ => x - b
  let R := S.image shift
  have add_back (x : ℕ) (hx : x ∈ S) : shift x + b = x :=
    Nat.sub_add_cancel (bd x hx).1
  have inj : Set.InjOn shift ↑S := by
    intro x hx y hy h
    exact (add_back x hx).symm.trans ((congrArg (· + b) h).trans (add_back y hy))
  have back (x : ℕ) (hx : x ∈ R) : x + b ∈ S ∧ x ≤ a := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h := bd y hy
    have e := add_back y hy
    exact ⟨by rw [e]; exact hy,by omega⟩
  have aux : Control R (fun x => t (x+b)) (fun x => W (x+b)) := by
    intro x hx l hl r hr hlx hxr
    have h := hw _ (back x hx).1 _ (back l hl).1 _ (back r hr).1 (by omega) (by omega)
    simpa only [Nat.add_sub_add_right] using h
  have h := total_wait (a:=a) (fun x hx => (back x hx).2) aux
    (fun x hx => hT _ (back x hx).1)
  unfold R at h
  rw [sum_image inj] at h
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => by rw [add_back x hx])) h

/-- Several ranges. The first summand is paid per occupied range, the
second only for its width. -/
theorem total_wait_family {I : Type*} (s : Finset I) (R : I → Finset ℕ)
    (t W : I → ℕ → ℕ) (base width : I → ℕ) {z : ℕ}
    (bd : ∀ i ∈ s, ∀ x ∈ R i, base i ≤ x ∧ x ≤ base i + width i)
    (hw : ∀ i ∈ s, Control (R i) (t i) (W i))
    (hT : ∀ i ∈ s, ∀ x ∈ R i, W i x ≤ T)
    (hz : ∀ i ∈ s, width i ≤ z) :
    ∑ i ∈ s, ∑ x ∈ R i, (W i x - t i x) ≤
      s.card * (2*T) + (Nat.log 2 z + 1) * (4 * ∑ i ∈ s, width i) := by
  calc
    _ ≤ ∑ i ∈ s, (2*T + (Nat.log 2 z + 1) * (4*width i)) := by
      apply sum_le_sum
      intro i hi
      refine (total_wait_on (bd i hi) (hw i hi) (hT i hi)).trans ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.log_mono_right (hz i hi)) 1)) _
    _ = _ := by simp only [sum_add_distrib, ← mul_sum]
                simp
                ring

end LargeTransversals.Upper.Waiting

end

section

/-!
# Earliest departure times and snapshots

All arrivals at time `d` are available when sending at time `d`. Earliest
departure is computed with the final set of tags. The snapshot lemmas
show that this agrees with the chronological rule, including at ties.
-/

namespace LargeTransversals.Upper.Clock

open Finset
noncomputable section

variable {R S : Finset ℕ} {t s : ℕ → ℕ}
variable {x e d l r y w d' T c : ℕ}

theorem Ready.mono (h : Ready R t x d) (le : d ≤ d') : Ready R t x d' := by
  obtain ⟨l,hl,r,hr,lx,xr,hb⟩ := h
  exact ⟨l,hl,r,hr,lx,xr,hb.trans le⟩

theorem Ready.mono_set (h : Ready R t x d) (sub : R ⊆ S) : Ready S t x d := by
  obtain ⟨l,hl,r,hr,lx,xr,hb⟩ := h
  exact ⟨l,sub hl,r,sub hr,lx,xr,hb⟩

theorem ready_bound (h : Ready R t x d) :
    ∃ l ∈ R, ∃ r ∈ R, l < x ∧ x < r ∧ t l < d ∧ t r < d := by
  obtain ⟨l,hl,r,hr,lx,xr,hb⟩ := h
  exact ⟨l,hl,r,hr,lx,xr,by omega⟩

/-- The minimum of the horizon and all costs of strict brackets. -/
def wait (R : Finset ℕ) (t : ℕ → ℕ) (T x : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ d, T ≤ d ∨ Ready R t x d from ⟨T,Or.inl le_rfl⟩)

/-- A departure also requires the pivot itself to have arrived. -/
def depart (R : Finset ℕ) (t : ℕ → ℕ) (T x : ℕ) : ℕ := max (t x) (wait R t T x)

/-- An attempted delivery, with charge `c`. The search may reject a late one. -/
def delivery (R : Finset ℕ) (t : ℕ → ℕ) (T x c : ℕ) : ℕ := depart R t T x + c

theorem wait_le_iff : wait R t T x ≤ d ↔ T ≤ d ∨ Ready R t x d := by
  classical
  unfold wait
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m,le,h | h⟩
    · exact Or.inl (h.trans le)
    · exact Or.inr (h.mono le)
  · exact fun h => ⟨d,le_rfl,h⟩

theorem wait_le : wait R t T x ≤ T := wait_le_iff.mpr (Or.inl le_rfl)

theorem wait_control (R : Finset ℕ) (t : ℕ → ℕ) (T : ℕ) :
    Waiting.Control R t (wait R t T) := by
  intro x _ l hl r hr lx xr
  exact wait_le_iff.mpr (Or.inr ⟨l,hl,r,hr,lx,xr,le_rfl⟩)

theorem depart_le_iff : depart R t T x ≤ d ↔ t x ≤ d ∧ (T ≤ d ∨ Ready R t x d) := by
  rw [depart, max_le_iff, wait_le_iff]

theorem depart_le (h : t x ≤ T) : depart R t T x ≤ T :=
  depart_le_iff.mpr ⟨h,Or.inl le_rfl⟩

theorem time_le_depart : t x ≤ depart R t T x := le_max_left _ _

theorem depart_ready (h : depart R t T x < T) : Ready R t x (depart R t T x) :=
  (depart_le_iff.mp le_rfl).2.resolve_left (Nat.not_le_of_gt h)

theorem deliver_ready (hc : 0 < c) (h : delivery R t T x c ≤ T) :
    Ready R t x (depart R t T x) := by
  unfold delivery at h
  exact depart_ready (by omega)

/-- Both candidate guards exist, and each is paid by the same delivery. -/
theorem guards (hc : 0 < c) (h : delivery R t T x c ≤ T) :
    (∃ a, a < x ∧ Chosen R t x (depart R t T x) a) ∧
    (∃ b, x < b ∧ Chosen R t x (depart R t T x) b) :=
  choose_both (deliver_ready hc h)

theorem deliver_paid (h : Chosen R t x (depart R t T x) e) :
    t e + Nat.dist x e + c ≤ delivery R t T x c :=
  telescope h le_rfl

theorem depart_sub : depart R t T x - t x = wait R t T x - t x := by
  unfold depart
  omega

/-- Absolute-coordinate waiting bound for the actual departure times. -/
theorem total_depart {b z : ℕ} (bd : ∀ x ∈ R, b ≤ x ∧ x ≤ b + z) (t : ℕ → ℕ) (T : ℕ) :
    ∑ x ∈ R, (depart R t T x - t x) ≤ 2*T + (Nat.log 2 z + 1) * (4*z) := by
  simp only [depart_sub]
  exact Waiting.total_wait_on bd (wait_control R t T) (fun _ _ => wait_le)

/-- Reading all earlier tags suffices for readiness. -/
theorem ready_earlier (sub : S ⊆ R) (past : ∀ y ∈ R, t y < d → y ∈ S) :
    Ready S t x d ↔ Ready R t x d := by
  refine ⟨fun h => h.mono_set sub,?_⟩
  rintro ⟨l,hl,r,hr,lx,xr,hb⟩
  exact ⟨l,past _ hl (by omega),r,past _ hr (by omega),lx,xr,hb⟩

/-- Online test of a departure from a reached position. -/
theorem depart_snapshot (lt : d < T) (sub : S ⊆ R)
    (past : ∀ y ∈ R, t y < d → y ∈ S) :
    depart R t T x ≤ d ↔ t x ≤ d ∧ Ready S t x d := by
  rw [depart_le_iff, ready_earlier sub past, or_iff_right (Nat.not_le_of_gt lt)]

theorem depart_filter (lt : d < T) :
    depart R t T x ≤ d ↔ t x ≤ d ∧ Ready (R.filter (fun y => t y ≤ d)) t x d :=
  depart_snapshot lt (filter_subset _ _) (fun _ hy h => mem_filter.mpr ⟨hy,h.le⟩)

/-- All weak witness endpoints are earlier too. In particular late tags
cannot change which cuts are valid or cheapest. -/
theorem eligible_earlier (sub : S ⊆ R) (past : ∀ y ∈ R, t y < d → y ∈ S) :
    Eligible S t x d e ↔ Eligible R t x d e := by
  constructor
  · rintro (⟨a,l,hl,hr,hb⟩ | ⟨a,r,hl,hr,hb⟩)
    · exact Or.inl ⟨a,l,sub hl,sub hr,hb⟩
    · exact Or.inr ⟨a,r,sub hl,sub hr,hb⟩
  · rintro (⟨a,l,hl,hr,lx,xr,hb⟩ | ⟨a,r,hl,hr,lx,xr,hb⟩)
    · exact Or.inl ⟨a,l,past _ hl (by omega),past _ hr (by omega),lx,xr,hb⟩
    · exact Or.inr ⟨a,r,past _ hl (by omega),past _ hr (by omega),lx,xr,hb⟩

theorem chosen_earlier (sub : S ⊆ R) (past : ∀ y ∈ R, t y < d → y ∈ S) :
    Chosen S t x d e ↔ Chosen R t x d e := by
  simp only [Chosen, eligible_earlier sub past]

/-- Any two bounding tags in a slot of width at most `g` permit a
temporary pivot, even when no tag at `x` was assigned. -/
theorem temporary {g : ℕ} (hl : l ∈ R) (hr : r ∈ R) (lx : l < x) (xr : x < r)
    (tL : t l ≤ T) (tR : t r ≤ T) (width : r-l ≤ g) :
    Ready R t x (T+g+1) :=
  ⟨l,hl,r,hr,lx,xr,by omega⟩

end
end LargeTransversals.Upper.Clock

end

section

/-!
# Disjoint ranges and a simultaneous waiting estimate

Each index represents one color in one slot. Unoccupied slots may be
omitted from the index set. The length charge counts each rail edge at
most once, including when several colors occupy the same block.
-/

namespace LargeTransversals.Upper.Clock

open Finset
noncomputable section

variable {R S : Finset ℕ} {x y z e d a b : ℕ} {t : ℕ → ℕ}

/-- The closed range of the recorded positions. -/
def InRange (R : Finset ℕ) (x : ℕ) : Prop :=
  ∃ l ∈ R, ∃ r ∈ R, l ≤ x ∧ x ≤ r

theorem inRange_of_mem (hx : x ∈ R) : InRange R x := ⟨x,hx,x,hx,le_rfl,le_rfl⟩

theorem InRange.mono (hx : InRange R x) (sub : R ⊆ S) : InRange S x := by
  obtain ⟨l,hl,r,hr,lx,xr⟩ := hx
  exact ⟨l,sub hl,r,sub hr,lx,xr⟩

theorem InRange.between (hx : InRange R x) (hy : InRange R y)
    (lo : min x y ≤ z) (hi : z ≤ max x y) : InRange R z := by
  obtain ⟨l,hl,r,hr,lx,xr⟩ := hx
  obtain ⟨u,hu,v,hv,uy,yv⟩ := hy
  rcases le_total x y with h | h
  · exact ⟨l,hl,v,hv,by omega⟩
  · exact ⟨u,hu,r,hr,by omega⟩

theorem Ready.inRange (h : Ready R t x d) : InRange R x := by
  obtain ⟨l,hl,r,hr,lx,xr,_⟩ := h
  exact ⟨l,hl,r,hr,lx.le,xr.le⟩

theorem Eligible.inRange (h : Eligible R t x d e) : InRange R x := by
  rcases h with ⟨_,l,hl,he,lx,xe,_⟩ | ⟨_,r,he,hr,ex,xr,_⟩
  · exact ⟨l,hl,e,he,lx,xe⟩
  · exact ⟨e,he,r,hr,ex,xr⟩

theorem InRange.separate (hx : InRange R x) (hy : InRange R y)
    (ha : InRange S a) (hb : InRange S b) (apart : ∀ z, InRange R z → InRange S z → False) :
    max x y < min a b ∨ max a b < min x y := by
  by_contra! bad
  let z := max (min x y) (min a b)
  apply apart z
  · exact hx.between hy (by unfold z; omega) (by unfold z; omega)
  · exact ha.between hb (by unfold z; omega) (by unfold z; omega)

/-- Bounding positions, both set to zero for the empty range. -/
def low (R : Finset ℕ) : ℕ := if h : R.Nonempty then R.min' h else 0
def high (R : Finset ℕ) : ℕ := if h : R.Nonempty then R.max' h else 0
def width (R : Finset ℕ) : ℕ := high R - low R

theorem range_bound (h : x ∈ R) : low R ≤ x ∧ x ≤ low R + width R := by
  have hR : R.Nonempty := ⟨x,h⟩
  have ha := min'_le R x h
  have hb := le_max' R x h
  simp only [width, low, high, dite_eq_left hR]
  omega

theorem high_le {n : ℕ} (bd : ∀ x ∈ R, x ≤ n) : high R ≤ n := by
  unfold high
  split
  · exact bd _ (max'_mem _ _)
  · exact Nat.zero_le n

theorem width_le {n : ℕ} (bd : ∀ x ∈ R, x ≤ n) : width R ≤ n :=
  (Nat.sub_le _ _).trans (high_le bd)

theorem inRange_of_edge (hx : x ∈ Ico (low R) (high R)) : InRange R x := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hx
  by_cases h : R.Nonempty
  · simp only [low,high,dite_eq_left h] at lo hi
    exact ⟨_,min'_mem R h,_,max'_mem R h,lo,hi.le⟩
  · simp [high,h] at hi

variable {I : Type*} {s : Finset I} {tags : I → Finset ℕ} {n : ℕ}

/-- Closed ranges are disjoint, including at their endpoints. -/
def Apart (s : Finset I) (tags : I → Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z, InRange (tags i) z → InRange (tags j) z → False

theorem sum_width_le (bd : ∀ i ∈ s, ∀ x ∈ tags i, x ≤ n) (ap : Apart s tags) :
    ∑ i ∈ s, width (tags i) ≤ n := by
  let E := fun i => Ico (low (tags i)) (high (tags i))
  have disj : (s : Set I).PairwiseDisjoint E := by
    intro i hi j hj ne
    exact disjoint_left.mpr (fun x hx hy =>
      ap _ hi _ hj ne x (inRange_of_edge hx) (inRange_of_edge hy))
  have sub : s.biUnion E ⊆ range n := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le (high_le (bd i hi)))
  have card := card_le_card sub
  rw [card_biUnion disj, card_range] at card
  simpa only [E,Nat.card_Ico,width] using card

/-- Total waiting charge for previously occupied slots. The bound also
applies to a subfamily, for example only nonretired labels. -/
theorem sum_depart_le (bd : ∀ i ∈ s, ∀ x ∈ tags i, x ≤ n) (ap : Apart s tags)
    (t : ℕ → ℕ) (T : ℕ) :
    ∑ i ∈ s, ∑ x ∈ tags i, (depart (tags i) t T x - t x) ≤
      s.card * (2*T) + (Nat.log 2 n + 1) * (4*n) := by
  simp only [depart_sub]
  refine (Waiting.total_wait_family s tags (fun _ => t) (fun i => wait (tags i) t T)
    (fun i => low (tags i)) (fun i => width (tags i))
    (fun _ _ _ hx => range_bound hx) (fun _ _ => wait_control _ _ _)
    (fun _ _ _ _ => wait_le) (fun i hi => width_le (bd i hi))).trans ?_
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_width_le bd ap))) _

end
end LargeTransversals.Upper.Clock

end

section

/-!
# Coordinates of a read-only history and a reverse trace

The index identifies a color and a slot. Different indices have disjoint
closed ranges. A missing range is restored one point at a time, except that
a first untagged pivot can use one initial interval. The list of moves is
in reverse-play order, with the latest move appended at the end.
-/

namespace LargeTransversals.Upper.Clock

open Finset

/-- The departure clock is a function of position alone, even if many
links issue in the same transmission. For a temporary untagged pivot the
caller can assign its one admissible departure time. -/
structure Book (I : Type*) where
  tags : I → Finset ℕ
  time : ℕ → ℕ
  send : ℕ → ℕ
  live : I → Bool
  apart : ∀ i j, i ≠ j → ∀ z, InRange (tags i) z → InRange (tags j) z → False

/-- A step at an ordinary or initial temporary pivot. In a missing range
a recorded pivot is its own guard. -/
structure Move (I : Type*) where
  slot : I
  pivot : ℕ
  guard : ℕ
  charge : ℕ

variable {I : Type*}

/-- Edges counted on the original rail. -/
def Move.gap (m : Move I) : ℕ := Nat.dist m.pivot m.guard

/-- The joint loss of link charge and gap width. -/
def Move.cost (m : Move I) : ℕ := m.gap + m.charge

namespace Book

/-- The conditions on an incoming link, before choosing its guard.
`b` is the current budget at its target. -/
structure Ticket (B : Book I) (i : I) (x c b : ℕ) : Prop where
  positive : 0 < c
  arrive : B.send x + c ≤ b
  tagged : x ∈ B.tags i → B.time x ≤ B.send x
  ready : Ready (B.tags i) B.time x (B.send x)

/-- Cut an intact range, restore an untagged first interval, or insert
just one tag in an absent range. -/
def Choice (B : Book I) (i : I) (x e : ℕ) : Prop :=
  ((B.live i = true ∨ x ∉ B.tags i) ∧ Chosen (B.tags i) B.time x (B.send x) e) ∨
  (B.live i = false ∧ x ∈ B.tags i ∧ e = x)

/-- A trace includes partial histories. The first pivot can be temporary.
Each subsequent move starts with budget equal to the previous guard's time. -/
inductive Trace (B : Book I) (start : ℕ) : List (Move I) → ℕ → Prop where
  | nil : Trace B start [] start
  | append {L : List (Move I)} {b : ℕ} {m : Move I}
      (before : Trace B start L b)
      (pay : B.Ticket m.slot m.pivot m.charge b)
      (reg : L ≠ [] → m.pivot ∈ B.tags m.slot)
      (choice : B.Choice m.slot m.pivot m.guard) :
      Trace B start (L ++ [m]) (B.time m.guard)

/-- A prospective pivot cannot recur or touch any earlier cut.
For a live range all eligible choices avoid all earlier cut edges. -/
structure Available (B : Book I) (m : Move I) (i : I) (x : ℕ) : Prop where
  earlier : B.send x < B.time m.guard
  fresh : x ≠ m.pivot
  outside : x < min m.pivot m.guard ∨ max m.pivot m.guard < x
  intact : B.live i = true → ∀ e, Eligible (B.tags i) B.time x (B.send x) e →
    max x e ≤ min m.pivot m.guard ∨ max m.pivot m.guard ≤ min x e

end Book
end LargeTransversals.Upper.Clock

end
