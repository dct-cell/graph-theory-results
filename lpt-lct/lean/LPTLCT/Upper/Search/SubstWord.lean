module

public import LPTLCT.Upper.Search.SpliceLayout
public import LPTLCT.Upper.Search.RamseyTrim
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

section

/-!
# Substitution along one intact rail

Use a separate letter for each exposed end. The provisional circuit
identifies some of these letters in pairs. An option for an end is a cut
in an earlier interval, with a second coordinate prescribing the detours.
-/

namespace LargeTransversals.Upper.Search.Subst

open Splice

variable {α β : Type*} {t N : ℕ}

/-- Each exposed letter occurs once in the unpaired word. The provisional
pairing may only identify exposed letters, and yields a single circuit. -/
structure OpenWord [DecidableEq α] (w : Word α) (e : Fin t → α) : Prop where
  distinct : Function.Injective e
  once : ∀ i, (letters w).count (e i) = 1
  closed : ∃ q : α → α, Circuit (w.map (Prod.map q q)) ∧
    ∀ a ∈ letters w, ∀ b ∈ letters w, q a = q b → a ≠ b → a ∈ Set.range e

/-- The first letter gives an earlier detour in its second-coordinate
order. The second letter leads to the assigned exposed end. -/
def insertions (e d : Fin t → α) (p r : Equiv.Perm (Fin t)) : Word α :=
  List.ofFn fun i => (d (r i), e (p i))

/-- The supplied letters can encode any fixed pairing in the order of the
second coordinates, including the two extremes with consecutive pairs in
between. -/
def Possible [DecidableEq α] [LinearOrder β] (w : Word α)
    (e d : Fin t → α) (x : Fin N → Fin t → β) : Prop :=
  ∃ (s : Fin t → Fin N) (p r : Equiv.Perm (Fin t)), StrictMono s ∧
    (∀ i j, r i < r j ↔ x (s i) (p i) < x (s j) (p j)) ∧
    Circuit (w ++ insertions e d p r)

/-- The fixed word is rotated so that its closing rail contains the
parent intervals. Options in distinct intervals have different second
coordinates. -/
def Substitution : Prop :=
  ∀ {t N : ℕ} {α β : Type*} [DecidableEq α] [LinearOrder β]
    {w : Word α} {e d : Fin t → α}, 0 < t → Even t →
    OpenWord w e → PairCount (List.ofFn d) → (∀ j, d j ∉ letters w) →
    Ramsey.matrixBound t ≤ N → ∀ x : Fin N → Fin t → β,
    (∀ i j, i ≠ j → ∀ a b, x i a ≠ x j b) → Possible w e d x

/-- The options available to each label in every common parent interval.
The root may be at either end of its private interval. -/
structure Slots (P : Type*) (t R d : ℕ) where
  root : P → ℕ
  lo : P → ℕ
  hi : P → ℕ
  hull : ∀ p, lo p ≤ root p ∧ root p ≤ hi p
  short : ∀ p, 50 * (hi p - lo p) ≤ d
  apart : ∀ i j, i ≠ j → d ≤ 2 * Nat.dist (root i) (root j)
  options : Fin R → Fin t → Finset P
  ordered : ∀ i j, i < j → ∀ a b p q, p ∈ options i a → q ∈ options j b → root p < root q

variable {P γ : Type*} {R d : ℕ}

/-- A rectangular array of distinct available options on an untouched
rail. The two lists retain the complete cuts in their original order. -/
structure Slots.Selected (S : Slots P t R d) (forbid : Finset P) (c : List γ)
    (left right : γ → ℕ) (N : ℕ) where
  head : List γ
  tail : List γ
  split : c = head ++ tail
  index : Fin N → Fin R
  increasing : StrictMono index
  chosen : Fin N → Fin t → P
  eligible : ∀ i a, chosen i a ∈ S.options (index i) a
  avoids : ∀ i a, chosen i a ∉ forbid
  distinct : Function.Injective (fun z : Fin N × Fin t => chosen z.1 z.2)
  before : ∀ z ∈ head, ∀ i a, right z < S.lo (chosen i a)
  after : ∀ z ∈ tail, ∀ i a, S.hi (chosen i a) < left z

/-- The size bound is linear in the number of cuts. -/
def Screening : Prop :=
  ∀ {P γ : Type*} [DecidableEq P] {t R d N B : ℕ} (S : Slots P t R d)
    (forbid : Finset P) (c : List γ) (left right : γ → ℕ),
    0 < d → 0 < t → N * (B + 1) + B ≤ R →
    (∀ i a, B + t ≤ (S.options i a).card) → forbid.card ≤ B → c.length ≤ B →
    c.Pairwise (fun i j => right i ≤ left j) →
    (∀ z ∈ c, left z ≤ right z ∧ 50 * (right z - left z) ≤ d) →
    Nonempty (S.Selected forbid c left right N)

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# Finding common parent intervals on an untouched rail

For each interval choose a distinct option for each end. Inspect the first
N intervals. If these do not lie to the left of the first cut, some
selected interval reaches the cut. All options from later intervals then
lie strictly beyond the cut, by root spacing. Discard the first N and
continue on the remaining cuts.
-/

namespace LargeTransversals.Upper.Search.Subst

open Finset

variable {P γ : Type*} {t R d N : ℕ}

private theorem representatives [DecidableEq P] (opts : Fin t → Finset P) (bad : Finset P)
    (size : ∀ i, bad.card + t ≤ (opts i).card) :
    ∃ f : Fin t → P, Function.Injective f ∧ ∀ i, f i ∈ opts i ∧ f i ∉ bad := by
  induction t generalizing bad with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    have hn : ¬ opts 0 ⊆ bad := fun h => by
      have := (size 0).trans (card_le_card h)
      omega
    obtain ⟨p,hp,np⟩ := not_subset.mp hn
    obtain ⟨f,inj,ok⟩ := ih (fun i => opts i.succ) (insert p bad) (by
      intro i
      rw [card_insert_of_notMem np]
      have hi := size i.succ
      omega)
    have hf (i) : f i ∈ opts i.succ ∧ f i ≠ p ∧ f i ∉ bad := by
      simpa only [mem_insert, not_or] using ok i
    refine ⟨Fin.cons p f, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · simp [fun i => (hf i).2.1.symm]
      · simp [fun i => (hf i).2.1]
      · simpa only [Fin.cons_succ, Fin.succ_inj] using @inj _ _
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hp np
      | succ i => simpa using And.intro (hf i).1 (hf i).2.2

namespace Slots

variable (S : Slots P t R d)

theorem clear_of_later (_hd : 0 < d) {p q : P} (before : S.root p < S.root q)
    {l r : ℕ} (small : 50 * (r - l) ≤ d) (reaches : l ≤ S.hi p) :
    r < S.lo q := by
  have gap := S.apart p q (fun h => before.ne (congrArg S.root h))
  rw [Nat.dist_eq_sub_of_le before.le] at gap
  have hp := S.hull p
  have hq := S.hull q
  have sp := S.short p
  have sq := S.short q
  omega

private theorem choose_gap (hd : 0 < d) (p : Fin R → Fin t → P)
    (ordered : ∀ i j, i < j → ∀ a b, S.root (p i a) < S.root (p j b))
    (left right : γ → ℕ) (c : List γ)
    (ord : c.Pairwise (fun i j => right i ≤ left j))
    (short : ∀ z ∈ c, left z ≤ right z ∧ 50 * (right z - left z) ≤ d)
    (o : ℕ) (room : o + N * (c.length + 1) ≤ R) :
    ∃ (h u : List γ) (s : Fin N → Fin R), c = h ++ u ∧ StrictMono s ∧
      (∀ i, o ≤ (s i).val) ∧
      (∀ z ∈ h, ∀ i a, right z < S.lo (p (s i) a)) ∧
      (∀ z ∈ u, ∀ i a, S.hi (p (s i) a) < left z) := by
  induction c generalizing o with
  | nil =>
    simp only [List.length_nil, zero_add, mul_one] at room
    refine ⟨[], [], fun i => ⟨o + i.val, by omega⟩, rfl, ?_, ?_, by simp, by simp⟩
    · intro i j hij
      exact Nat.add_lt_add_left hij o
    · exact fun i => Nat.le_add_right o i.val
  | cons z u ih =>
    rw [List.length_cons, Nat.mul_succ] at room
    have hr : o + N ≤ R := by omega
    let first : Fin N → Fin R := fun i => ⟨o + i.val, by omega⟩
    obtain ⟨least, ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨sz, sz'⟩ : (left z ≤ right z ∧ 50 * (right z - left z) ≤ d) ∧
        ∀ w ∈ u, left w ≤ right w ∧ 50 * (right w - left w) ≤ d := by
      simpa only [List.forall_mem_cons] using short
    by_cases near : ∀ i a, S.hi (p (first i) a) < left z
    · refine ⟨[], z :: u, first, rfl, fun _ _ hij => Nat.add_lt_add_left hij o,
        fun _ => Nat.le_add_right _ _, by simp, ?_⟩
      intro w hw i a
      rcases List.mem_cons.mp hw with rfl | hw
      · exact near i a
      · exact (near i a).trans_le (sz.1.trans (least w hw))
    · push Not at near
      obtain ⟨i,a,hp⟩ := near
      obtain ⟨h,t,s,eq,sm,lo,pre,post⟩ := ih ord' sz' (o + N) (by omega)
      refine ⟨z :: h, t, s, by rw [eq, List.cons_append], sm, fun j => by
        have := lo j
        omega, ?_, post⟩
      intro w hw j b
      rcases List.mem_cons.mp hw with rfl | hw
      · have hlt : first i < s j :=
          Nat.lt_of_lt_of_le (show (first i).val < o + N from Nat.add_lt_add_left i.isLt o) (lo j)
        exact S.clear_of_later hd (ordered _ _ hlt a b) sz.2 hp
      · exact pre _ hw j b

theorem Selected.ordered {S : Slots P t R d} {forbid : Finset P} {c : List γ}
    {left right : γ → ℕ} (A : S.Selected forbid c left right N)
    {i j : Fin N} (hij : i < j) (a b : Fin t) :
    S.root (A.chosen i a) < S.root (A.chosen j b) :=
  S.ordered _ _ (A.increasing hij) _ _ _ _ (A.eligible i a) (A.eligible j b)

end Slots

theorem screening : Screening := by
  intro P γ _ t R d N B S forbid c left right hd _ room enough bad cap ord short
  choose p hp using fun i => representatives (S.options i) forbid
    (fun a => (Nat.add_le_add_right bad t).trans (enough i a))
  have ordered (i j) (hij : i < j) (a b) : S.root (p i a) < S.root (p j b) :=
    S.ordered i j hij a b _ _ ((hp i).2 a).1 ((hp j).2 b).1
  have room' := (Nat.mul_le_mul_left N (Nat.succ_le_succ cap)).trans
    ((Nat.le_add_right _ _).trans room)
  obtain ⟨h,u,s,eq,sm,_,pre,post⟩ :=
    S.choose_gap hd p ordered left right c ord short 0 (by simpa using room')
  refine ⟨h, u, eq, s, sm, fun i => p (s i), fun i a => ((hp _).2 a).1,
    fun i a => ((hp _).2 a).2, ?_, pre, post⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  change p (s i) a = p (s j) b at he
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ((ordered _ _ (sm lt) a b).ne (congrArg S.root he)).elim
  · exact congrArg (Prod.mk i) ((hp _).1 he)
  · exact ((ordered _ _ (sm gt) b a).ne (congrArg S.root he.symm)).elim

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# Even color classes and adjacent pairs

Components in the unpaired cut word need only have an even number of
exposed ends. We put ends in consecutive equal-colored pairs, starting
with a prescribed end. The evenness test also applies after any change
of coordinates.
-/

namespace LargeTransversals.Upper.Search.Subst

open Splice List

variable {α I : Type*} {t : ℕ}

/-- A coloring that is constant on fibers. -/
def Respects (c : I → α) (f : I → Bool) : Prop := ∀ i j, c i = c j → f i = f j

/-- Every color occurs evenly. -/
def EvenList [DecidableEq α] (l : List α) : Prop := ∀ a, l.count a % 2 = 0

theorem evenList_of_paired [DecidableEq α] {l : List α} (h : PairCount l) :
    EvenList l := by
  intro a
  by_cases ha : a ∈ l
  · rw [h a ha]
  · rw [count_eq_zero_of_not_mem ha]

/-- All fibers have even size, in a form permitting a color to be a union
of fibers. -/
def Balanced (c : Fin t → α) : Prop :=
  ∀ f, Respects c f → (finRange t).countP f % 2 = 0

theorem permuted_positions (p : Equiv.Perm (Fin t)) :
    ((finRange t).map p).Perm (finRange t) := by
  apply (perm_ext_iff_of_nodup ((nodup_finRange t).map p.injective) (nodup_finRange t)).mpr
  intro i
  exact iff_of_true (mem_map.mpr ⟨p.symm i, mem_finRange _, p.apply_symm_apply _⟩)
    (mem_finRange _)

theorem permuted_list (c : Fin t → α) (p : Equiv.Perm (Fin t)) :
    (ofFn (c ∘ p)).Perm (ofFn c) := by
  rw [ofFn_eq_map, ofFn_eq_map, ← map_map]
  exact (permuted_positions p).map c

theorem Balanced.reindex {c : Fin t → α} (bal : Balanced c) (p : Equiv.Perm (Fin t)) :
    Balanced (c ∘ p) := by
  intro f hf
  have h : Respects c (f ∘ p.symm) := by
    intro i j hij
    exact hf _ _ (by simpa using hij)
  have eq := (permuted_positions p.symm).countP_eq f
  rw [countP_map] at eq
  rw [← eq]
  exact bal _ h

private inductive Dyads (c : I → α) : List I → Prop where
  | nil : Dyads c []
  | cons {x y l} : c x = c y → Dyads c l → Dyads c (x :: y :: l)

private theorem Dyads.count {c : I → α} {l : List I} (d : Dyads c l)
    {f : I → Bool} (h : Respects c f) : l.countP f % 2 = 0 := by
  induction d with
  | nil => rfl
  | cons hxy _ ih =>
    rw [countP_cons, countP_cons, h _ _ hxy]
    split <;> omega

private theorem Dyads.adjacent {c : I → α} {l : List I} (d : Dyads c l) :
    ∀ (k : ℕ) (hk : 2*k + 1 < l.length), c l[2*k] = c l[2*k+1] := by
  induction d with
  | nil => intro k hk; simp at hk
  | cons hxy _ ih =>
    intro k hk
    cases k with
    | zero => exact hxy
    | succ k =>
      have h := ih k (by simp only [List.length_cons] at hk; omega)
      simpa only [Nat.mul_succ, Nat.add_assoc, List.getElem_cons_succ] using h

private theorem make_dyads [DecidableEq α] (c : I → α) (l : List I)
    (h : EvenList (l.map c)) :
    ∃ u : List I, u.Perm l ∧ u.head? = l.head? ∧ Dyads c u := by
  classical
  cases l with
  | nil => exact ⟨[], .refl _, rfl, .nil⟩
  | cons a l =>
    have mod := h (c a)
    rw [map_cons, count_cons_self] at mod
    have pos : 0 < (l.map c).count (c a) := by omega
    obtain ⟨b,hb,hba⟩ := mem_map.mp (count_pos_iff.mp pos)
    have per := (perm_cons_erase hb).cons a
    have he : EvenList ((l.erase b).map c) := by
      intro y
      have hy := h y
      rw [(per.map c).count_eq y, map_cons, map_cons, hba, count_cons, count_cons] at hy
      split at hy <;> omega
    obtain ⟨u,pu,_,hu⟩ := make_dyads c (l.erase b) he
    exact ⟨a :: b :: u, ((pu.cons b).cons a).trans per.symm, rfl, .cons hba.symm hu⟩
termination_by l.length
decreasing_by
  subst_vars
  have len := per.length_eq
  simp only [List.length_cons] at len ⊢
  omega

theorem even_predicate [DecidableEq α] (c : I → α) (l : List I)
    (h : EvenList (l.map c)) {f : I → Bool} (hf : Respects c f) :
    l.countP f % 2 = 0 := by
  obtain ⟨u,p,_,hd⟩ := make_dyads c l h
  rw [← p.countP_eq]
  exact hd.count hf

theorem EvenList.countP [DecidableEq α] {l : List α} (h : EvenList l) (f : α → Bool) :
    l.countP f % 2 = 0 := by
  apply even_predicate id l (by simpa using h)
  exact fun _ _ he => congrArg f he

theorem balanced_of_even [DecidableEq α] {c : Fin t → α} (h : EvenList (ofFn c)) :
    Balanced c := by
  rw [ofFn_eq_map] at h
  exact fun _ => even_predicate c _ h

/-- Place a prescribed end first and arrange the positions in adjacent
pairs with equal colors. -/
theorem paired_permutation [DecidableEq α] [NeZero t] (c : Fin t → α)
    (h : EvenList (ofFn c)) (first : Fin t) :
    ∃ p : Equiv.Perm (Fin t), p 0 = first ∧
      ∀ (k : ℕ) (hk : 2*k + 1 < t),
        c (p ⟨2*k, by omega⟩) = c (p ⟨2*k+1,hk⟩) := by
  have p0 := perm_cons_erase (mem_finRange first)
  have ev : EvenList ((first :: (finRange t).erase first).map c) := by
    intro a
    rw [← (p0.map c).count_eq a, ← ofFn_eq_map]
    exact h a
  obtain ⟨u,perm,head,dyads⟩ := make_dyads c _ ev
  have pu := perm.trans p0.symm
  have len := pu.length_eq.trans length_finRange
  let f (i : Fin t) := u[i.val]'(by omega)
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨i,hi,eq⟩ := mem_iff_getElem.mp (pu.mem_iff.mpr (mem_finRange a))
    exact ⟨⟨i, by omega⟩, eq⟩
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,rfl⟩)
  refine ⟨p, ?_, ?_⟩
  · have non : 0 < u.length := by rw [len]; exact NeZero.pos _
    have he : some (f 0) = u.head? := by
      change some u[0] = u.head?
      rw [head?_eq_getElem?, getElem?_eq_getElem non]
    exact Option.some.inj (he.trans head)
  · intro k hk
    exact dyads.adjacent k (by omega)

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# The second order under an adjacent exchange

Comparisons against an outside position are unchanged for each moving
label. If the two moving labels cross in the second order, no outsider
can lie between them, so the second order of the slots stays fixed. If
they do not cross, their two ranks are transposed.
-/

namespace LargeTransversals.Upper.Search.Subst

open Finset Equiv

variable {β : Type*} [LinearOrder β] {t : ℕ}

/-- Ordering the positions by their distinct second coordinates. -/
theorem exists_ranks (f : Fin t → β) (inj : Function.Injective f) :
    ∃ r : Equiv.Perm (Fin t), ∀ i j, r i < r j ↔ f i < f j := by
  let down (i) := univ.filter fun j => f j < f i
  have lt (i) : (down i).card < t := by
    have lt' : (down i).card < (univ : Finset (Fin t)).card :=
      card_lt_card ⟨filter_subset _ _, fun h =>
        (lt_irrefl _ (mem_filter.mp (h (mem_univ i))).2)⟩
    simpa using lt'
  let r (i) : Fin t := ⟨(down i).card, lt i⟩
  have mono {i j} (h : f i < f j) : r i < r j := by
    have sub : down i ⊆ down j := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hk).2).trans h⟩
    have big : i ∈ down j := mem_filter.mpr ⟨mem_univ _, h⟩
    exact card_lt_card (s := down i) (t := down j) ⟨sub, fun u =>
      lt_irrefl _ (mem_filter.mp (u big)).2⟩
  have rinj : Function.Injective r := by
    intro i j he
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact (ne_of_lt (mono h) he).elim
    · exact inj h
    · exact (ne_of_lt (mono h) he.symm).elim
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
    ⟨rinj, rfl⟩), ?_⟩
  intro i j
  change r i < r j ↔ _
  refine ⟨fun h => ?_, mono⟩
  rcases lt_trichotomy (f i) (f j) with h' | h' | h'
  · exact h'
  · exact (h.ne (congrArg r (inj h'))).elim
  · exact (h.asymm (mono h')).elim

private theorem opposite {I : Type*} {f g : I → β} (hf : Function.Injective f)
    (hg : Function.Injective g) {i j : I} (h : f i < f j ↔ g i < g j) :
    f j < f i ↔ g j < g i := by
  by_cases eq : i = j
  · simp [eq]
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
    or_iff_left (hf.ne eq), or_iff_left (hg.ne eq), h]

private theorem switched {I : Type*} [DecidableEq I] {a b : I} (ab : a ≠ b)
    (f g : I → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (outside : ∀ i, i ≠ a → i ≠ b → ∀ j, f i < f j ↔ g i < g j) :
    (∀ i j, f i < f j ↔ g i < g j) ∨
    (∀ i j, f (swap a b i) < f (swap a b j) ↔ g i < g j) := by
  by_cases stable : f a < f b ↔ g a < g b
  · left
    intro i j
    by_cases hia : i = a
    · subst i
      by_cases hja : j = a
      · simp [hja]
      by_cases hjb : j = b
      · exact hjb.symm ▸ stable
      exact opposite hf hg (outside _ hja hjb _)
    by_cases hib : i = b
    · subst i
      by_cases hja : j = a
      · exact hja.symm ▸ opposite hf hg stable
      by_cases hjb : j = b
      · simp [hjb]
      exact opposite hf hg (outside _ hja hjb _)
    exact outside _ hia hib _
  right
  have gap (i) (ia : i ≠ a) (ib : i ≠ b) : f i < f a ↔ f i < f b := by
    constructor
    · intro h
      by_contra nh
      have hi := (lt_of_le_of_ne (le_of_not_gt nh) (hf.ne ib.symm))
      have hi' := (opposite hf hg (outside _ ia ib b)).mp hi
      exact stable (iff_of_false (hi.trans h).not_gt
        (hi'.trans ((outside _ ia ib a).mp h)).not_gt)
    · intro h
      by_contra nh
      have hi := (lt_of_le_of_ne (le_of_not_gt nh) (hf.ne ia.symm))
      have hi' := (opposite hf hg (outside _ ia ib a)).mp hi
      exact stable (iff_of_true (hi.trans h) (hi'.trans ((outside _ ia ib b).mp h)))
  have outside' (i) (ia : i ≠ a) (ib : i ≠ b) (j) :
      f (swap a b i) < f (swap a b j) ↔ g i < g j := by
    rw [swap_apply_of_ne_of_ne ia ib, ← outside _ ia ib j]
    by_cases hja : j = a
    · rw [hja, swap_apply_left]
      exact (gap i ia ib).symm
    by_cases hjb : j = b
    · rw [hjb, swap_apply_right]
      exact gap i ia ib
    rw [swap_apply_of_ne_of_ne hja hjb]
  have hab : f (swap a b a) < f (swap a b b) ↔ g a < g b := by
    rw [swap_apply_left, swap_apply_right]
    rcases lt_or_gt_of_ne (hf.ne ab) with h | h
    · exact iff_of_false h.not_gt (fun ha => stable (iff_of_true h ha))
    · exact iff_of_true h (by
        by_contra hn
        exact stable (iff_of_false h.not_gt hn))
  have op := @opposite _ _ _ (f ∘ swap a b) g (hf.comp (swap a b).injective) hg
  intro i j
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · simp [hja]
    by_cases hjb : j = b
    · subst j
      exact hab
    exact op (outside' _ hja hjb _)
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      exact op hab
    by_cases hjb : j = b
    · simp [hjb]
    exact op (outside' _ hja hjb _)
  exact outside' _ hia hib _

/-- A homogeneous block of options from the ordered pair theorem. -/
structure Homogeneous (x : Fin t → Fin t → β) : Prop where
  distinct : ∀ i j, i ≠ j → ∀ u v, x i u ≠ x j v
  same : ∀ i j a b, i < j → a < b → ∀ u v, (x i u < x j v ↔ x a u < x b v)

/-- Ranks counted in the second order. -/
def Ranked (x : Fin t → Fin t → β) (p r : Equiv.Perm (Fin t)) : Prop :=
  ∀ i j, r i < r j ↔ x i (p i) < x j (p j)

theorem Homogeneous.switch {x : Fin t → Fin t → β} (hx : Homogeneous x)
    {p r : Equiv.Perm (Fin t)} (hr : Ranked x p r)
    {a b : Fin t} (adj : a.val + 1 = b.val) :
    Ranked x ((swap a b).trans p) ((swap a b).trans r) ∨
    Ranked x ((swap a b).trans p) r := by
  let s := swap a b
  let f := fun i => x i (p i)
  let g := fun i => x (s i) (p i)
  have ab : a ≠ b := by omega
  have hf : Function.Injective f := fun i j h => by
    by_contra ne
    exact hx.distinct _ _ ne _ _ h
  have hg : Function.Injective g := fun i j h => by
    by_contra ne
    exact hx.distinct _ _ (s.injective.ne ne) _ _ h
  have outside (i) (ia : i ≠ a) (ib : i ≠ b) (j) : f i < f j ↔ g i < g j := by
    have si : s i = i := swap_apply_of_ne_of_ne ia ib
    have mt : i < j ↔ s i < s j := by
      rw [si]
      simp only [s, swap_apply_def]
      split_ifs <;> omega
    rcases lt_trichotomy i j with lt | eq | gt
    · exact hx.same _ _ _ _ lt (mt.mp lt) _ _
    · simp [eq]
    · have gt' : s j < s i :=
        lt_of_le_of_ne (le_of_not_gt (mt.not.mp gt.not_gt)) (s.injective.ne gt.ne)
      exact opposite hf hg (hx.same _ _ _ _ gt gt' _ _)
  rcases switched ab f g hf hg outside with h | h
  · left
    intro i j
    have eq := (hr (s i) (s j)).trans (h (s i) (s j))
    simpa only [f, g, s, swap_apply_self, Equiv.trans_apply] using eq
  · right
    intro i j
    have eq := h (s i) (s j)
    simp only [s, swap_apply_self, g, f] at eq
    exact (hr i j).trans eq

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# Exchanging adjacent labels merges circuits

Use an invariant Boolean coloring to distinguish two components. If an
exchange crosses such a cut, evenness of the two old fiber systems forces
a coloring of the new system to agree across the two positions. The proof
therefore gives actual component containment even when the second order
also changes at this exchange.
-/

namespace LargeTransversals.Upper.Search.Subst

open Equiv List

variable {α β : Type*} {t : ℕ}

/-- The component test in the union of two systems of equalities. -/
def Compatible (A : Fin t → α) (B : Fin t → β) (f : Fin t → Bool) : Prop :=
  Respects A f ∧ Respects B f

private theorem pullback {A : Fin t → α} {f : Fin t → Bool} (p : Equiv.Perm (Fin t))
    (h : Respects A f) : Respects (A ∘ p) (f ∘ p) :=
  fun _ _ h' => h _ _ h'

private theorem unswap {A : Fin t → α} {f : Fin t → Bool} {i j : Fin t}
    (h : Respects (A ∘ swap i j) f) : Respects A (f ∘ swap i j) := by
  intro u v eq
  exact h _ _ (by simpa only [Function.comp_apply, swap_apply_self] using eq)

private theorem unchanged {I : Type*} [DecidableEq I] {g : I → α} {i j : I}
    (eq : g i = g j) : g ∘ swap i j = g := by
  exact funext (apply_swap_eq_self eq)

private theorem parity_switch {i j : Fin t} {h f : Fin t → Bool} (sep : h i ≠ h j)
    (old : (finRange t).countP (fun k => (h k == h i) && f k) % 2 = 0)
    (new : (finRange t).countP (fun k => (h k == h i) && f (swap i j k)) % 2 = 0) :
    f i = f j := by
  have ij : i ≠ j := fun eq => sep (congrArg h eq)
  have pe := perm_cons_erase (mem_finRange i)
  have hj := (mem_cons.mp (pe.mem_iff.mp (mem_finRange j))).resolve_left ij.symm
  have perm := pe.trans ((perm_cons_erase hj).cons i)
  let tail := ((finRange t).erase i).erase j
  have nod : (i :: j :: tail).Nodup := perm.nodup_iff.mp (nodup_finRange _)
  have nt := nodup_cons.mp nod
  have eq : tail.countP (fun k => (h k == h i) && f (swap i j k)) =
      tail.countP (fun k => (h k == h i) && f k) := by
    apply countP_congr
    intro k hk
    have ki : k ≠ i := fun e => nt.1 (mem_cons.mpr (Or.inr (e ▸ hk)))
    have kj : k ≠ j := fun e => (nodup_cons.mp nt.2).1 (e ▸ hk)
    rw [swap_apply_of_ne_of_ne ki kj]
  rw [perm.countP_eq, countP_cons, countP_cons] at old new
  rw [eq] at new
  simp only [swap_apply_left, swap_apply_right, beq_self_eq_true,
    Bool.true_and, Bool.and_eq_true, beq_iff_eq, sep.symm, false_and, ite_false, tail] at old new
  cases fi : f i <;> cases fj : f j <;> simp [fi, fj] at old new ⊢ <;> omega

private theorem merge {A : Fin t → α} {B : Fin t → β} {i j : Fin t}
    (ba : Balanced A) (bb : Balanced B)
    {h f : Fin t → Bool} (hh : Compatible A B h) (sep : h i ≠ h j)
    (ha : Respects (A ∘ swap i j) f) (hb : Respects B f) :
    Compatible A B f ∧ f i = f j := by
  have hf := unswap ha
  have eq : f i = f j := by
    apply parity_switch sep
    · apply bb
      intro u v e
      simp only [hh.2 u v e, hb u v e]
    · apply ba
      intro u v e
      have hv : f (swap i j u) = f (swap i j v) := hf u v e
      simp only [hh.1 u v e, hv]
  rw [unchanged eq] at hf
  exact ⟨⟨hf,hb⟩,eq⟩

private theorem rotate_three {A : Fin t → α} {a b c : Fin t}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : A a = A b) :
    (A ∘ swap b c) ∘ swap a b = A ∘ swap a c := by
  funext k
  by_cases ka : k = a
  · simp only [ka, Function.comp_apply, swap_apply_left]
  by_cases kb : k = b
  · simp only [kb, Function.comp_apply, swap_apply_right,
      swap_apply_of_ne_of_ne ab ac, swap_apply_of_ne_of_ne ab.symm bc, eq]
  by_cases kc : k = c
  · simp only [kc, Function.comp_apply, swap_apply_of_ne_of_ne ac.symm bc.symm,
      swap_apply_right, eq]
  simp only [Function.comp_apply, swap_apply_of_ne_of_ne ka kb,
    swap_apply_of_ne_of_ne kb kc, swap_apply_of_ne_of_ne ka kc]

/-- An adjacent exchange of two labels on the same old pair, in the
presence of a separating coloring, joins the next pair. -/
theorem exchange_merges {A : Fin t → α} {B : Fin t → β} {a b c : Fin t}
    (ba : Balanced A) (bb : Balanced B)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : A a = A b)
    {h f : Fin t → Bool} (hh : Compatible A B h) (sep : h b ≠ h c)
    (ha : Respects (A ∘ swap b c) f)
    (hb : Respects (B ∘ swap a b) f ∨ Respects B f) :
    Compatible A B f ∧ f a = f c := by
  rcases hb with hb | hb
  · have h' := pullback (swap a b) ha
    rw [rotate_three ab ac bc eq] at h'
    have sep' : h a ≠ h c := (hh.1 a b eq).trans_ne sep
    have out := merge ba bb hh sep' h' (unswap hb)
    have fixed : f b = f a := by
      simpa only [Function.comp_apply, swap_apply_left, swap_apply_right]
        using out.1.1 a b eq
    rw [unchanged fixed.symm] at out
    exact out
  · have out := merge ba bb hh sep ha hb
    exact ⟨out.1, (out.1.1 a b eq).trans out.2⟩

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# Joining a row of pairs from right to left

The label at slot i connects to the preceding side of slot i+1. Hence
the inherited colors are shifted by one. We fix the last label, which
is responsible for closing the original rail. Every step joins two
successive pairs without separating any previously joined positions.
-/

namespace LargeTransversals.Upper.Search.Subst

open Equiv Splice

variable {α β γ : Type*} {t : ℕ} [LinearOrder γ]

/-- The exposed end immediately preceding each second-order detour. -/
def previous (c : Fin t → α) (p : Equiv.Perm (Fin t)) : Fin t → α :=
  c ∘ ((finRotate t).symm.trans p)

theorem previous_rotate (c : Fin t → α) (p : Equiv.Perm (Fin t)) (i : Fin t) :
    previous c p (finRotate t i) = c (p i) := by
  simp only [previous, Function.comp_apply, trans_apply, symm_apply_apply]

private theorem rotate_next {a b : Fin t} (hab : a.val + 1 = b.val) :
    finRotate t a = b := by
  cases t with
  | zero => exact a.elim0
  | succ n =>
    have h : a.val < n := by omega
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (by simpa only [Fin.lt_last_iff_ne_last] using
      (show a < Fin.last n from h)), hab]

private theorem previous_swap (c : Fin t → α) (p : Equiv.Perm (Fin t))
    {a b z : Fin t} (ab : a.val + 1 = b.val) (bz : b.val + 1 = z.val) :
    previous c ((swap a b).trans p) = previous c p ∘ swap b z := by
  have ha := (finRotate t).symm_apply_eq.mpr (rotate_next ab).symm
  have hb := (finRotate t).symm_apply_eq.mpr (rotate_next bz).symm
  funext k
  have h := (finRotate t).symm.injective.swap_apply b z k
  rw [ha,hb] at h
  simp only [previous, Function.comp_apply, trans_apply, h]

private theorem step {x : Fin t → Fin t → γ} (hx : Homogeneous x)
    {c : Fin t → α} {d : Fin t → β} (bc : Balanced c) (bd : Balanced d)
    {p r : Equiv.Perm (Fin t)} (rank : Ranked x p r)
    {a b z : Fin t} (ab : a.val + 1 = b.val) (bz : b.val + 1 = z.val)
    (eq : previous c p a = previous c p b) :
    ∃ p' r' : Equiv.Perm (Fin t), Ranked x p' r' ∧
      (∀ i : Fin t, b < i → p' i = p i) ∧
      (∀ i : Fin t, i < a → previous c p' i = previous c p i) ∧
      ∀ f, Compatible (previous c p') (d ∘ r') f →
        Compatible (previous c p) (d ∘ r) f ∧ f a = f z := by
  by_cases joined : ∀ f, Compatible (previous c p) (d ∘ r) f → f b = f z
  · exact ⟨p,r,rank,fun _ _ => rfl,fun _ _ => rfl,
      fun f hf => ⟨hf,(hf.1 a b eq).trans (joined f hf)⟩⟩
  push Not at joined
  obtain ⟨h,old,sep⟩ := joined
  let p' := (swap a b).trans p
  obtain ⟨r',rank',changed⟩ : ∃ r' : Equiv.Perm (Fin t), Ranked x p' r' ∧
      (r' = (swap a b).trans r ∨ r' = r) := by
    rcases hx.switch rank ab with hr | hr
    · exact ⟨_,hr,.inl rfl⟩
    · exact ⟨_,hr,.inr rfl⟩
  have shift : previous c p' = previous c p ∘ swap b z := previous_swap c p ab bz
  refine ⟨p', r', rank', ?_, ?_, ?_⟩
  · intro i hi
    simp only [p', trans_apply, swap_apply_of_ne_of_ne
      (show i ≠ a by omega) (show i ≠ b by omega)]
  · intro i hi
    simp only [shift, Function.comp_apply, swap_apply_of_ne_of_ne
      (show i ≠ b by omega) (show i ≠ z by omega)]
  · intro f hf
    have ha := hf.1
    rw [shift] at ha
    apply exchange_merges (bc.reindex _) (bd.reindex r) (by omega) (by omega)
      (by omega) eq old sep ha
    rcases changed with rfl | rfl
    · exact Or.inl hf.2
    · exact Or.inr hf.2

/-- k as yet unprocessed pairs followed by a connected suffix. -/
private theorem sweep {x : Fin t → Fin t → γ} (hx : Homogeneous x)
    {c : Fin t → α} {d : Fin t → β} (bc : Balanced c) (bd : Balanced d)
    (k : ℕ) (room : 2*k + 2 ≤ t) {p r : Equiv.Perm (Fin t)} (rank : Ranked x p r)
    (pairs : ∀ j, j < k → ∀ i l : Fin t, i.val = 2*j → l.val = 2*j+1 →
      previous c p i = previous c p l)
    (joined : ∀ f, Compatible (previous c p) (d ∘ r) f →
      ∀ i l : Fin t, 2*k ≤ i.val → 2*k ≤ l.val → f i = f l) :
    ∃ p' r' : Equiv.Perm (Fin t), Ranked x p' r' ∧
      (∀ i : Fin t, 2*k ≤ i.val → p' i = p i) ∧
      ∀ f, Compatible (previous c p') (d ∘ r') f → ∀ i l, f i = f l := by
  induction k generalizing p r with
  | zero =>
    exact ⟨p,r,rank,fun _ _ => rfl,fun f hf i l => joined f hf i l (by omega) (by omega)⟩
  | succ k ih =>
    let a : Fin t := ⟨2*k,by omega⟩
    let b : Fin t := ⟨2*k+1,by omega⟩
    let z : Fin t := ⟨2*k+2,by omega⟩
    have va : a.val = 2*k := rfl
    have vb : b.val = 2*k+1 := rfl
    have vz : z.val = 2*k+2 := rfl
    have eq := pairs k (Nat.lt_succ_self k) a b rfl rfl
    obtain ⟨p',r',rank',right,left,keep⟩ := step hx bc bd rank (a := a) (b := b)
      (z := z) rfl rfl eq
    have pairs' (j) (hj : j < k) (i l : Fin t) (hi : i.val = 2*j) (hl : l.val = 2*j+1) :
        previous c p' i = previous c p' l := by
      rw [left i (by omega), left l (by omega)]
      exact pairs j (by omega) i l hi hl
    have joined' (f) (hf : Compatible (previous c p') (d ∘ r') f)
        (i l : Fin t) (hi : 2*k ≤ i.val) (hl : 2*k ≤ l.val) : f i = f l := by
      obtain ⟨ok,az⟩ := keep f hf
      have anchor (j : Fin t) (hj : 2*k ≤ j.val) : f j = f z := by
        by_cases ja : j = a
        · exact ja.symm ▸ az
        by_cases jb : j = b
        · exact jb.symm ▸ (ok.1 a b eq).symm.trans az
        exact joined f ok j z (by omega)
          (by omega)
      exact (anchor i hi).trans (anchor l hl).symm
    obtain ⟨q,s,rs,unchanged,done⟩ := ih (by omega) rank' pairs' joined'
    exact ⟨q,s,rs,fun i hi => (unchanged i (by omega)).trans (right i (by omega)),
      done⟩

/-- A homogeneous set of options suffices for arbitrary even first fibers,
with the prescribed end in the last slot. -/
theorem arrange [DecidableEq α] {x : Fin (t+1) → Fin (t+1) → γ}
    (hx : Homogeneous x) (ht : Even (t+1))
    {c : Fin (t+1) → α} {d : Fin (t+1) → β}
    (hc : EvenList (List.ofFn c)) (bd : Balanced d) (first : Fin (t+1)) :
    ∃ p r : Equiv.Perm (Fin (t+1)), Ranked x p r ∧ p (Fin.last t) = first ∧
      ∀ f, Compatible (previous c p) (d ∘ r) f → ∀ i l, f i = f l := by
  obtain ⟨u,start,pairs⟩ := paired_permutation c hc first
  let p := (finRotate (t+1)).trans u
  have hp : previous c p = c ∘ u := by
    funext i
    simp only [previous, p, Function.comp_apply, trans_apply, apply_symm_apply]
  have hstart : p (Fin.last t) = first := by
    simp only [p, trans_apply, finRotate_last, start]
  have inj : Function.Injective (fun i => x i (p i)) := by
    intro i j h
    by_contra ne
    exact hx.distinct i j ne _ _ h
  obtain ⟨r,hr⟩ := exists_ranks _ inj
  obtain ⟨m,hm⟩ := ht
  let k := m - 1
  have top : 2*k+2 = t+1 := by unfold k; omega
  have pair (j) (hj : j ≤ k) (i l : Fin (t+1)) (hi : i.val = 2*j) (hl : l.val = 2*j+1) :
      previous c p i = previous c p l := by
    rw [hp, Function.comp_apply, Function.comp_apply]
    have ei : i = ⟨2*j,by omega⟩ := Fin.ext hi
    have el : l = ⟨2*j+1,by omega⟩ := Fin.ext hl
    rw [ei, el]
    exact pairs j (by omega)
  have last (f) (hf : Compatible (previous c p) (d ∘ r) f)
      (i l : Fin (t+1)) (hi : 2*k ≤ i.val) (hl : 2*k ≤ l.val) : f i = f l := by
    rcases lt_trichotomy i l with il | il | il
    · exact hf.1 i l (pair _ le_rfl i l (by omega) (by omega))
    · exact congrArg f il
    · exact (hf.1 l i (pair _ le_rfl l i (by omega) (by omega))).symm
  obtain ⟨q,s,rs,fix,ok⟩ := sweep hx (balanced_of_even hc) bd k top.le (p := p) (r := r)
    hr (fun j hj => pair j hj.le) last
  exact ⟨q,s,rs,(fix (Fin.last t) (by simp only [Fin.val_last]; omega)).trans hstart,ok⟩

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# A circuit with its provisional pairing removed

After separating the two occurrences of each provisional letter, every
remaining component has evenly many exposed incidences. Opening one rail
leaves an exposed end in the component of the preceding end of that rail.
Both facts follow from counting incidences of a Boolean coloring.
-/

namespace LargeTransversals.Upper.Search.Subst

open Splice List

variable {α : Type*} {t : ℕ}

/-- The edges of a word respect the coloring. -/
def Plain (u : Word α) (f : α → Bool) : Prop := ∀ x ∈ u, f x.1 = f x.2

/-- A component can be encoded by all its invariant Boolean predicates. -/
def component (u : Word α) (x : α) : Set (α → Bool) := {f | Plain u f ∧ f x = true}

theorem component_edge {u : Word α} {x : α × α} (h : x ∈ u) :
    component u x.1 = component u x.2 := by
  ext f
  change (Plain u f ∧ f x.1 = true) ↔ Plain u f ∧ f x.2 = true
  exact and_congr_right fun hf => by rw [hf _ h]

theorem Plain.equal {u : Word α} {x y : α} {f : α → Bool} (h : Plain u f)
    (eq : component u x = component u y) : f x = f y := by
  have hh : f x = true ↔ f y = true := by
    have he : f ∈ component u x ↔ f ∈ component u y := by rw [eq]
    simpa only [component, Set.mem_ofPred_eq, h, true_and] using he
  exact Bool.eq_iff_iff.mpr hh

theorem Plain.maps {u : Word α} {f : α → Bool} (h : Plain u f) :
    (u.map Prod.fst).map f = (u.map Prod.snd).map f := by
  rw [map_map,map_map]
  exact map_congr_left h

theorem Plain.parity {u : Word α} {f : α → Bool} (h : Plain u f) :
    (letters u).countP f % 2 = 0 := by
  have e := congrArg (fun l : List Bool => l.countP id) h.maps
  simp only [countP_map, Function.id_comp] at e
  unfold letters
  rw [countP_append, countP_map, countP_map, e]
  omega

private theorem letter_map (w : Word α) (q : α → α) :
    letters (w.map (Prod.map q q)) = (letters w).map q := by
  simp only [letters, map_append, map_map]
  rfl

private theorem rails_map (w : Word α) (q : α → α) :
    Rails (w.map (Prod.map q q)) = (Rails w).map (Prod.map q q) := by
  unfold Rails
  rw [← zip_map, map_rotate, map_map, map_map, map_map, map_map]
  rfl

theorem split_rail {w : Word α} (h : w ≠ []) :
    ∃ (u : Word α) (a b : α), Rails w = u ++ [(a,b)] ∧
      ∀ v : Word α, Rails (w ++ v) =
        u ++ (a :: v.map Prod.snd).zip (v.map Prod.fst ++ [b]) := by
  rcases w with _ | ⟨⟨b,z⟩,tail⟩
  · exact (h rfl).elim
  let c := z :: tail.map Prod.snd
  let r := tail.map Prod.fst
  let a := c.getLast (by simp [c])
  have len : c.dropLast.length = r.length := by simp [c,r]
  have cut : z :: tail.map Prod.snd = c.dropLast ++ [a] :=
    (dropLast_append_getLast (show c ≠ [] by simp [c])).symm
  refine ⟨c.dropLast.zip r,a,b,?_,?_⟩
  · rw [rails_head,cut,zip_append len]
    rfl
  · intro v
    rw [cons_append, rails_head, map_append, map_append, ← cons_append, cut,
      append_assoc, append_assoc, zip_append len]
    rfl

theorem letters_append_perm (u v : Word α) :
    (letters (u ++ v)).Perm (letters u ++ letters v) := by
  simp only [letters,map_append,append_assoc]
  exact (Perm.refl _).append (perm_append_comm_assoc _ _ _)

namespace OpenWord

variable [DecidableEq α] {w : Word α} {e : Fin t → α}

theorem mem (hw : OpenWord w e) (i) : e i ∈ letters w :=
  count_pos_iff.mp (by rw [hw.once i]; decide)

theorem twice (hw : OpenWord w e) {x : α} (hx : x ∈ letters w)
    (out : x ∉ Set.range e) : (letters w).count x = 2 := by
  obtain ⟨q,hc,ok⟩ := hw.closed
  have h := hc.1 (q x) (by rw [letter_map]; exact mem_map.mpr ⟨x,hx,rfl⟩)
  rw [letter_map,count_eq_countP,countP_map] at h
  rw [count_eq_countP,← h]
  apply countP_congr
  intro y hy
  simp only [beq_iff_eq,Function.comp_apply]
  exact ⟨fun hxy => congrArg q hxy, fun he => by
    by_contra ne
    exact out (ok x hx y hy he.symm (Ne.symm ne))⟩

theorem paired (hw : OpenWord w e) :
    PairCount (letters w ++ ofFn e) := by
  intro x hx
  rw [count_append]
  by_cases h : x ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [hw.once,ofFn_eq_map,count_map_of_injective _ _ hw.distinct,count_finRange]
  · have no : x ∉ ofFn e := fun h' => h (mem_ofFn.mp h')
    rw [hw.twice ((mem_append.mp hx).resolve_right no) h,count_eq_zero_of_not_mem no]

/-- Invariance along the rails and agreement on exposed ends determines
the coloring of the entire word. -/
theorem determined (hw : OpenWord w e) {f : α → Bool} (hf : Plain (Rails w) f)
    (ends : ∀ i j, f (e i) = f (e j)) :
    ∀ x ∈ letters w, ∀ y ∈ letters w, f x = f y := by
  classical
  obtain ⟨q,hc,ok⟩ := hw.closed
  have fiber (x) (hx : x ∈ letters w) (y) (hy : y ∈ letters w) (eq : q x = q y) :
      f x = f y := by
    by_cases xy : x = y
    · rw [xy]
    obtain ⟨i,rfl⟩ := ok _ hx _ hy eq xy
    obtain ⟨j,rfl⟩ := ok _ hy _ hx eq.symm (Ne.symm xy)
    exact ends i j
  let g (z) := decide (∃ x ∈ letters w, q x = z ∧ f x = true)
  have pull (x) (hx : x ∈ letters w) : g (q x) = f x := by
    apply Bool.eq_iff_iff.mpr
    simp only [g,decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,eq,fy⟩
      exact (fiber x hx y hy eq.symm).trans fy
    · exact fun he => ⟨x,hx,rfl,he⟩
  have he : Plain (Rails (w.map (Prod.map q q))) g := by
    rw [rails_map]
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
    have hl : k.1 ∈ letters w := (rails_perm_letters w).mem_iff.mp
      (mem_letters.mpr ⟨k,hk,Or.inl rfl⟩)
    have hr : k.2 ∈ letters w := (rails_perm_letters w).mem_iff.mp
      (mem_letters.mpr ⟨k,hk,Or.inr rfl⟩)
    exact (pull k.1 hl).trans ((hf k hk).trans (pull k.2 hr).symm)
  have images (x) (hx : x ∈ letters w) :
      q x ∈ letters (Rails (w.map (Prod.map q q))) :=
    (rails_perm_letters _).mem_iff.mpr (by
      rw [letter_map]
      exact mem_map.mpr ⟨x,hx,rfl⟩)
  intro x hx y hy
  exact (pull x hx).symm.trans (((connected_iff _).mp hc.2 g he _ (images x hx)
    _ (images y hy)).trans (pull y hy))

/-- Handshaking on the full rails leaves an even number of exposed
letters in every component. -/
theorem even_components (hw : OpenWord w e)
    [DecidableEq (Set (α → Bool))] :
    EvenList (ofFn (component (Rails w) ∘ e)) := by
  intro color
  let f (x) := component (Rails w) x == color
  have hf : Plain (Rails w) f := fun _ h => congrArg (fun z => z == color) (component_edge h)
  have full := (evenList_of_paired hw.paired).countP f
  rw [countP_append, ← (rails_perm_letters w).countP_eq] at full
  have even := hf.parity
  have ends : (ofFn e).countP f % 2 = 0 := by omega
  rw [← map_ofFn,count_eq_countP,countP_map]
  exact ends

/-- After deleting the closing rail, its preceding side has access to
at least one exposed letter through the remaining rails. -/
theorem end_at_opening (hw : OpenWord w e) (ht : 0 < t) {u : Word α} {a b : α}
    (h : Rails w = u ++ [(a,b)]) : ∃ i, component u (e i) = component u a := by
  classical
  by_contra! missing
  let f (x) := decide (component u x = component u a)
  have hf : Plain u f := by
    intro z hz
    simp only [f, component_edge hz]
  have ha : f a = true := by simp [f]
  have he (i) : f (e i) = false := by simp [f,missing i]
  have no : (ofFn e).countP f = 0 := by
    apply countP_eq_zero.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := mem_ofFn.mp hx
    simp [he]
  have full := (evenList_of_paired hw.paired).countP f
  rw [countP_append, no, ← (rails_perm_letters w).countP_eq,h,
    (letters_append_perm _ _).countP_eq, countP_append] at full
  have even := hf.parity
  have hb : f b = true := by
    simp only [letters, map_cons, map_nil, nil_append, cons_append, countP_cons, countP_nil,
      ha, ite_true] at full
    cases hfb : f b
    · rw [hfb] at full
      simp only [Bool.false_eq_true, ite_false] at full
      unfold letters at even
      omega
    · rfl
  have hp : Plain (Rails w) f := by
    rw [h]
    intro z hz
    rcases mem_append.mp hz with hz | hz
    · exact hf z hz
    · obtain rfl := mem_singleton.mp hz
      exact ha.trans hb.symm
  have ma : a ∈ letters w := (rails_perm_letters w).mem_iff.mp
    (mem_letters.mpr ⟨(a,b), by simp [h], Or.inl rfl⟩)
  let i : Fin t := ⟨0,ht⟩
  have bad := hw.determined hp (fun i j => (he i).trans (he j).symm) a ma _ (hw.mem i)
  rw [ha,he] at bad
  contradiction

end OpenWord

end LargeTransversals.Upper.Search.Subst

end
