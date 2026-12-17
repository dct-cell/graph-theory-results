module

public import LPTLCT.Upper.Search.SubstWord
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

section

/-!
# Physical intervals for the earlier cuts of two roles

Each slot has a closed interval on the track. The bottom slots also
carry an interval on the short arc of the missed cycle. The order along
this arc may differ between the two roles. A choice is made before the
assignments of the labels and can serve either two or three labels.
-/

namespace LargeTransversals.Upper.Cube.Hull

structure Interval where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
  deriving DecidableEq, Repr

namespace Interval

def Before (a b : Interval) : Prop := a.hi < b.lo

def Apart (a b : Interval) : Prop := a.Before b ∨ b.Before a

def Contains (a b : Interval) : Prop := a.lo ≤ b.lo ∧ b.hi ≤ a.hi

def Has (a : Interval) (x : ℕ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def point (x : ℕ) : Interval := ⟨x,x,le_rfl⟩

variable {a b c d : Interval} {x : ℕ}

theorem Before.trans (h : a.Before b) (k : b.Before c) : a.Before c :=
  Nat.lt_trans (Nat.lt_of_lt_of_le h b.le) k

theorem Before.apart (h : a.Before b) : a.Apart b := Or.inl h

theorem Before.lo (h : a.Before b) : a.lo < b.lo := a.le.trans_lt h

theorem Before.hi (h : a.Before b) : a.hi < b.hi := Nat.lt_of_lt_of_le h b.le

theorem Before.sub (h : a.Before b) (ac : a.Contains c) (bd : b.Contains d) :
    c.Before d := ac.2.trans_lt (Nat.lt_of_lt_of_le h bd.1)

theorem Apart.symm (h : a.Apart b) : b.Apart a := Or.symm h

theorem Apart.sub (h : a.Apart b) (ac : a.Contains c) (bd : b.Contains d) :
    c.Apart d := h.elim (fun h' => Or.inl (h'.sub ac bd)) fun h' => Or.inr (h'.sub bd ac)

theorem Apart.disjoint (h : a.Apart b) (ha : a.Has x) (hb : b.Has x) : False := by
  rcases h with h | h
  · exact (Nat.not_lt_of_ge (hb.1.trans ha.2)) h
  · exact (Nat.not_lt_of_ge (ha.1.trans hb.2)) h

theorem Contains.refl (a : Interval) : a.Contains a := ⟨le_rfl,le_rfl⟩

theorem Contains.trans (h : a.Contains b) (k : b.Contains c) : a.Contains c :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Contains.has (h : a.Contains b) (hx : b.Has x) : a.Has x :=
  ⟨h.1.trans hx.1,hx.2.trans h.2⟩

end Interval

variable {j R : ℕ}

/-- One ordered family per level and role. The bottom order need only
be separated for distinct slots of the same role. -/
structure Family (j R : ℕ) where
  slots : Fin j → Bool → Fin R → Interval
  rank : Bool → Fin R → Interval
  ordered : ∀ l b i k, i < k → (slots l b i).Before (slots l b k)
  ranked : ∀ b i k, i ≠ k → (rank b i).Apart (rank b k)

/-- Every obstacle meets at most one slot at a given level and role. -/
def Thin (A : Family j R) (O : Finset Interval) : Prop :=
  ∀ l b, ∀ o ∈ O, ∀ i k, i < k → (A.slots l b i).Apart o ∨ (A.slots l b k).Apart o

/-- It suffices that both actual endpoints of every slot avoid the obstacle. -/
theorem thin_of_endpoints {A : Family j R} {O : Finset Interval}
    (h : ∀ o ∈ O, ∀ l b i, ¬o.Has (A.slots l b i).lo ∧ ¬o.Has (A.slots l b i).hi) :
    Thin A O := by
  intro l b o ho i k ik
  have lo := (h o ho l b i).2
  have hi := (h o ho l b k).1
  have sep := A.ordered l b i k ik
  unfold Interval.Has at lo hi
  unfold Interval.Apart Interval.Before
  unfold Interval.Before at sep
  omega

/-- The same choices work before and after dropping the third index.
The span of a whole strip, including the open gaps between its slots,
is free of all other chosen strips and all obstacles. -/
structure Pick (A : Family j R) (O : Finset Interval) where
  ix : Fin j → Bool → Fin 3 → Fin R
  span : Fin j → Bool → Interval
  increasing : ∀ l b, StrictMono (ix l b)
  holds : ∀ l b i, (span l b).Contains (A.slots l b (ix l b i))
  apart : ∀ l b m c, l ≠ m ∨ b ≠ c → (span l b).Apart (span m c)
  clear : ∀ l b, ∀ o ∈ O, (span l b).Apart o
  bottom : ∀ l : Fin j, l.val + 1 = j → ∀ b i c k, b ≠ c ∨ i ≠ k →
    (A.rank b (ix l b i)).Apart (A.rank c (ix l c k))

namespace Pick

variable {A : Family j R} {O : Finset Interval} (p : Pick A O)

def slot (l : Fin j) (b : Bool) (i : Fin 3) := A.slots l b (p.ix l b i)

def rank (l : Fin j) (b : Bool) (i : Fin 3) := A.rank b (p.ix l b i)

theorem contains (l b i) : (p.span l b).Contains (p.slot l b i) := p.holds l b i

theorem strict (l b) {i k : Fin 3} (h : i < k) :
    (p.slot l b i).Before (p.slot l b k) := A.ordered _ _ _ _ (p.increasing _ _ h)

theorem distinct (l b i m c k) (h : l ≠ m ∨ b ≠ c) :
    (p.slot l b i).Apart (p.slot m c k) :=
  (p.apart l b m c h).sub (p.contains _ _ _) (p.contains _ _ _)

theorem avoids (l b i) {o : Interval} (ho : o ∈ O) : (p.slot l b i).Apart o :=
  (p.clear _ _ _ ho).sub (p.contains _ _ _) (.refl _)

theorem rank_apart (l : Fin j) (hl : l.val+1 = j) (b i c k) (h : b ≠ c ∨ i ≠ k) :
    (p.rank l b i).Apart (p.rank l c k) :=
  p.bottom l hl b i c k h

end Pick

/-- Uniform selection bound for the simultaneous tests. -/
def Selection : Prop :=
  ∀ {j R M : ℕ}, j ≤ M → 20*M + 201 ≤ R →
    ∀ (A : Family j R) (O : Finset Interval), O.card ≤ 11 → Thin A O → Nonempty (Pick A O)

end LargeTransversals.Upper.Cube.Hull

end

section

/-!
# Simultaneously choosing disjoint intervals

Pick the least remaining right endpoint across the families. Every
overlapping interval contains that endpoint and hence each other
family loses at most one interval.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset

variable {ι α : Type*}

private theorem remove_one [DecidableEq α] {s : Finset α} {p : α → Prop} [DecidablePred p]
    (uniq : ∀ x ∈ s, ∀ y ∈ s, ¬p x → ¬p y → x = y) :
    s.card ≤ (s.filter p).card + 1 := by
  classical
  have le : (s.filter (fun x => ¬p x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨h,k⟩ := mem_filter.mp hx
    obtain ⟨l,m⟩ := mem_filter.mp hy
    exact uniq _ h _ l k m
  exact (card_filter_add_card_filter_not (s := s) p).symm.le.trans (Nat.add_le_add_left le _)

/-- An interval obstructing the earliest choice contains its right endpoint. -/
theorem endpoint {a b : Interval} (least : a.hi ≤ b.hi) (notFree : ¬a.Apart b) :
    b.Has a.hi :=
  ⟨le_of_not_gt (fun h => notFree (Or.inl h)), least⟩

/-- Simultaneous allocation by the earliest available right endpoint.
Only the candidates in a single family are assumed disjoint. -/
theorem greedy [Nonempty α] (I : Finset ι) (A : ι → α → Interval)
    (S : ι → Finset α) (many : ∀ i ∈ I, I.card ≤ (S i).card)
    (sep : ∀ i ∈ I, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → (A i x).Apart (A i y)) :
    ∃ f : ι → α, (∀ i ∈ I, f i ∈ S i) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i (f i)).Apart (A j (f j)) := by
  classical
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
    by_cases ex : I.Nonempty
    · let all := I.biUnion (fun i => (S i).image (Prod.mk i))
      have non : all.Nonempty := by
        obtain ⟨i,hi⟩ := ex
        obtain ⟨x,hx⟩ := card_pos.mp ((card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)).trans_le (many _ hi))
        exact ⟨(i,x),mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hx⟩⟩
      obtain ⟨⟨i,x⟩,choice,least⟩ := all.exists_min_image
        (fun e => (A e.1 e.2).hi) non
      have hi : i ∈ I ∧ x ∈ S i := by
        obtain ⟨a,ha,he⟩ := mem_biUnion.mp choice
        obtain ⟨b,hb,eq⟩ := mem_image.mp he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨ha,hb⟩
      let rest (j : ι) := (S j).filter (fun y => (A i x).Apart (A j y))
      have size (j) (hj : j ∈ I.erase i) : (I.erase i).card ≤ (rest j).card := by
        have h := (mem_erase.mp hj).2
        have meet (y) (hy : y ∈ S j) (bad : ¬(A i x).Apart (A j y)) :
            (A j y).Has (A i x).hi :=
          endpoint (least (j,y) (mem_biUnion.mpr ⟨_,h,mem_image_of_mem _ hy⟩)) bad
        have bound : (S j).card ≤ (rest j).card + 1 := by
          apply remove_one
          intro y hy z hz by' bz
          by_contra ne
          exact (sep j h _ hy _ hz ne).disjoint (meet y hy by') (meet z hz bz)
        rw [card_erase_of_mem hi.1]
        have hsize := many j h
        omega
      have dis (j) (hj : j ∈ I.erase i) (y) (hy : y ∈ rest j) (z) (hz : z ∈ rest j)
          (ne : y ≠ z) : (A j y).Apart (A j z) :=
        sep j (mem_erase.mp hj).2 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 ne
      obtain ⟨f,hf,good⟩ := ih _ (erase_ssubset hi.1) rest size dis
      let g (j) := if j = i then x else f j
      have ei : g i = x := ite_eq_left rfl
      have other (j) (hj : j ∈ I) (ne : j ≠ i) :
          g j = f j ∧ g j ∈ S j ∧ (A i x).Apart (A j (g j)) := by
        have e : g j = f j := ite_eq_right ne
        rw [e]
        exact ⟨rfl,mem_filter.mp (hf j (mem_erase.mpr ⟨ne,hj⟩))⟩
      refine ⟨g,?_,?_⟩
      · intro j hj
        by_cases ne : j = i
        · subst j
          rw [ei]
          exact hi.2
        exact (other _ hj ne).2.1
      · intro j hj k hk ne
        by_cases ji : j = i
        · subst j
          rw [ei]
          exact (other _ hk ne.symm).2.2
        by_cases ki : k = i
        · subst k
          rw [ei]
          exact (other _ hj ne).2.2.symm
        rw [(other _ hj ji).1,(other _ hk ki).1]
        exact good _ (mem_erase.mpr ⟨ji,hj⟩) _ (mem_erase.mpr ⟨ki,hk⟩) ne
    · rw [not_nonempty_iff_eq_empty.mp ex]
      exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩

end LargeTransversals.Upper.Cube.Hull

end

section

noncomputable section

/-!
# Two roles on the original arc

Six disjoint rank intervals from each role suffice, even if their orders
are unrelated to the physical slot order. Whichever third right endpoint
comes earlier gets its low three ranks. Give the high three to the other
role and sort the two triples by physical slot number.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset

/-- Three ranks from the first or the second half in physical order. -/
private theorem triple (r : Equiv.Perm (Fin 6)) (low : Bool) :
    ∃ f : Fin 3 → Fin 6, StrictMono f ∧ ∀ i, (r (f i)).val < 3 ↔ low = true := by
  let S := univ.filter (fun j : Fin 6 => j.val < 3 ↔ low = true)
  have card : S.card = 3 := by
    unfold S
    cases low <;> decide
  let U := S.image r.symm
  have count : U.card = 3 := (card_image_of_injective _ r.symm.injective).trans card
  refine ⟨U.orderEmbOfFin count,(U.orderEmbOfFin count).strictMono,?_⟩
  intro i
  obtain ⟨x,hx,e⟩ := mem_image.mp (U.orderEmbOfFin_mem count i)
  rw [← e,r.apply_symm_apply]
  exact (mem_filter.mp hx).2

private theorem rank_order {A : Fin 6 → Interval}
    (apart : ∀ i j, i ≠ j → (A i).Apart (A j)) :
    ∃ r : Equiv.Perm (Fin 6), ∀ i j, r i < r j ↔ (A i).Before (A j) := by
  have inj : Function.Injective (fun i => (A i).hi) := by
    intro i j eq
    by_contra ne
    exact (apart i j ne).elim (fun h => h.hi.ne eq) (fun h => h.hi.ne' eq)
  obtain ⟨r,ord⟩ := Search.Subst.exists_ranks _ inj
  refine ⟨r,fun i j => ?_⟩
  rw [ord]
  refine ⟨fun h => ?_, Interval.Before.hi⟩
  have ne : i ≠ j := fun e => (ne_of_lt h) (congrArg (fun x => (A x).hi) e)
  exact (apart _ _ ne).resolve_right fun k => k.hi.not_ge h.le

private theorem before_third {A B : Fin 6 → Interval}
    {p q : Equiv.Perm (Fin 6)} (a : ∀ i j, p i < p j ↔ (A i).Before (A j))
    (b : ∀ i j, q i < q j ↔ (B i).Before (B j))
    (cmp : (A (p.symm 2)).hi ≤ (B (q.symm 2)).hi)
    {i k : Fin 6} (hi : (p i).val < 3) (hk : ¬(q k).val < 3) :
    (A i).Before (B k) := by
  have h : (A i).hi ≤ (A (p.symm 2)).hi := by
    have lt : p i ≤ p (p.symm 2) := by
      rw [p.apply_symm_apply]
      exact (show (p i).val ≤ 2 by omega)
    rcases lt.eq_or_lt with e | e
    · exact le_of_eq (congrArg (fun x => (A x).hi) (p.injective e))
    · exact ((a _ _).mp e).hi.le
  have k' : q (q.symm 2) < q k := by
    rw [q.apply_symm_apply]
    exact (show 2 < (q k).val by omega)
  exact (h.trans cmp).trans_lt ((b _ _).mp k')

theorem split_six (A : Bool → Fin 6 → Interval)
    (apart : ∀ b i k, i ≠ k → (A b i).Apart (A b k)) :
    ∃ f : Bool → Fin 3 → Fin 6, (∀ b, StrictMono (f b)) ∧
      ∀ b i c k, b ≠ c ∨ i ≠ k → (A b (f b i)).Apart (A c (f c k)) := by
  choose r ord using fun b => rank_order (apart b)
  let m (b) := (A b ((r b).symm 2)).hi
  let first := decide (m false ≤ m true)
  let low (b : Bool) := if b then !first else first
  choose f mono side using fun b => triple (r b) (low b)
  have cross (i k) : (A false (f false i)).Apart (A true (f true k)) := by
    by_cases h : m false ≤ m true
    · left
      exact before_third (ord false) (ord true) h
        ((side _ i).mpr (by simp [low,first,h]))
        (fun hy => by simpa [low,first,h] using (side _ k).mp hy)
    · right
      exact before_third (ord true) (ord false) (le_of_not_ge h)
        ((side _ k).mpr (by simp [low,first,h]))
        (fun hy => by simpa [low,first,h] using (side _ i).mp hy)
  refine ⟨f,mono,?_⟩
  intro b i c k diff
  by_cases same : b = c
  · subst c
    exact apart b _ _ ((mono b).injective.ne (diff.resolve_left (not_not.mpr rfl)))
  cases b <;> cases c
  · exact (same rfl).elim
  · exact cross i k
  · exact (cross k i).symm
  · exact (same rfl).elim

end LargeTransversals.Upper.Cube.Hull

end

end

section

/-!
# Free assignments, simultaneous interval selection

Divide the slot indices into groups of six first. An obstacle meeting
two of the resulting spans would meet both the last slot of the earlier
six and the first slot of the later six. Thus the full spans lose at most
one candidate per obstacle. After selecting a span per family we can
make the last three-of-six choices independently in the second order.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset

variable {j R n : ℕ}

private def place (room : 6*n ≤ R) (r : Fin n) (i : Fin 6) : Fin R :=
  ⟨6*r.val+i.val,by omega⟩

private theorem place_mono (room : 6*n ≤ R) (r : Fin n) : StrictMono (place room r) :=
  fun _ _ h => Nat.add_lt_add_left h _

private theorem place_next (room : 6*n ≤ R) {r t : Fin n} (lt : r < t)
    (i k : Fin 6) : place room r i < place room t k := by
  simp only [place, Fin.mk_lt_mk]
  omega

private def strip (A : Family j R) (room : 6*n ≤ R) (e : Fin j × Bool) (r : Fin n) :
    Interval :=
  ⟨(A.slots e.1 e.2 (place room r 0)).lo,
    (A.slots e.1 e.2 (place room r 5)).hi,
    (A.ordered _ _ _ _ (place_mono room r (by decide : (0 : Fin 6) < 5))).lo.le.trans
      (Interval.le _)⟩

private theorem strip_holds (A : Family j R) (room : 6*n ≤ R) (e : Fin j × Bool)
    (r : Fin n) (i : Fin 6) :
    (strip A room e r).Contains (A.slots e.1 e.2 (place room r i)) := by
  constructor
  · rcases (show (0 : Fin 6) ≤ i from Fin.zero_le _).eq_or_lt with h | h
    · subst i
      exact le_rfl
    · exact (A.ordered _ _ _ _ (place_mono room r h)).lo.le
  · rcases (show i ≤ (5 : Fin 6) from i.le_last).eq_or_lt with h | h
    · subst i
      exact le_rfl
    · exact (A.ordered _ _ _ _ (place_mono room r h)).hi.le

private theorem disjoint_strips (A : Family j R) (room : 6*n ≤ R) (e : Fin j × Bool)
    {r t : Fin n} (ne : r ≠ t) : (strip A room e r).Apart (strip A room e t) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inl (A.ordered e.1 e.2 _ _ (place_next room lt 5 0))
  · exact Or.inr (A.ordered e.1 e.2 _ _ (place_next room gt 5 0))

private theorem strip_free {A : Family j R} {O : Finset Interval} (h : Thin A O)
    (room : 6*n ≤ R) (e : Fin j × Bool) {r t : Fin n} (lt : r < t)
    {o : Interval} (ho : o ∈ O) : (strip A room e r).Apart o ∨ (strip A room e t).Apart o := by
  have ord := A.ordered e.1 e.2 _ _ (place_next room lt 5 0)
  have alt := h e.1 e.2 o ho _ _ (place_next room lt 5 0)
  have lo := (A.slots e.1 e.2 (place room r 5)).le
  have hi := (A.slots e.1 e.2 (place room t 0)).le
  simp only [strip,Interval.Apart,Interval.Before] at *
  omega

private theorem pick_strips {A : Family j R} {O : Finset Interval}
    (h : Thin A O) (room : 6*n ≤ R) (need : 2*j+O.card ≤ n) (pos : 0 < n) :
    ∃ f : Fin j × Bool → Fin n,
      (∀ e, ∀ o ∈ O, (strip A room e (f e)).Apart o) ∧
      ∀ e d, e ≠ d → (strip A room e (f e)).Apart (strip A room d (f d)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let bad (e : Fin j × Bool) (o : Interval) :=
    univ.filter fun i => ¬(strip A room e i).Apart o
  let use (e : Fin j × Bool) := univ \ O.biUnion (bad e)
  have one (e) (o) (ho : o ∈ O) : (bad e o).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr t ht
    have nr := (mem_filter.mp hr).2
    have nt := (mem_filter.mp ht).2
    rcases lt_trichotomy r t with lt | eq | gt
    · exact ((strip_free h room e lt ho).elim nr nt).elim
    · exact eq
    · exact ((strip_free h room e gt ho).elim nt nr).elim
  have many (e) (_ : e ∈ (univ : Finset (Fin j × Bool))) :
      (univ : Finset (Fin j × Bool)).card ≤ (use e).card := by
    have bound := card_biUnion_le_card_mul O (bad e) 1 (one e)
    have count : (use e).card + (O.biUnion (bad e)).card = n := by
      unfold use
      rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨f,hf,good⟩ := greedy univ (strip A room) use many
    (fun e _ _ _ _ _ ne => disjoint_strips _ _ e ne)
  refine ⟨f,?_,fun e d => good e (mem_univ _) d (mem_univ _)⟩
  intro e o ho
  by_contra overlap
  exact (mem_sdiff.mp (hf e (mem_univ _))).2
    (mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨mem_univ _,overlap⟩⟩)

/-- The intervals are fixed independently of all later assignments
of the children. Two disjoint triples are retained in each level,
and at the bottom all six short-arc intervals are different. -/
theorem selection : Selection := by
  intro j R M hj size A O few thin
  let n := 2*M + 11
  have room : 6*n ≤ R := by unfold n; omega
  obtain ⟨f,free,apart⟩ := pick_strips thin room (by unfold n; omega) (by unfold n; omega)
  let ix (l : Fin j) (b : Bool) := place room (f (l,b))
  have ord (l b) : StrictMono (ix l b) := place_mono _ _
  let B (l : Fin j) (b : Bool) (i : Fin 6) := A.rank b (ix l b i)
  have sep (l b i k) (ne : i ≠ k) : (B l b i).Apart (B l b k) :=
    A.ranked b _ _ ((ord _ _).injective.ne ne)
  choose take increasing sides using fun l => split_six (B l) (sep l)
  refine ⟨⟨fun l b => ix l b ∘ take l b,
    fun l b => strip A room (l,b) (f (l,b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun l b => (ord l b).comp (increasing l b)
  · exact fun l b i => strip_holds A room (l,b) _ (take l b i)
  · exact fun l b m c ne => apart (l,b) (m,c)
      (fun eq => ne.elim (fun h => h (Prod.mk.inj eq).1) (fun h => h (Prod.mk.inj eq).2))
  · exact fun l b => free (l,b)
  · exact fun l _ b i c k ne => sides l b i c k ne

end LargeTransversals.Upper.Cube.Hull

end
