module

public import LPTLCT.Upper.Rail.Expansion
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

section

/-!
# Ordered families of detours

A row of the array `z` is the list of contacts of a detour. Coordinates in
a row need not be in increasing order. A group is a subset of rows. Distinct
groups must lie in disjoint intervals of the rail.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

variable {I : Type*} {r t : ℕ}

/-- Nonempty groups of rows with separated intervals of contacts. -/
def Ordered (z : I → Fin r → ℕ) (groups : Finset (Finset I)) : Prop :=
  (∀ A ∈ groups, A.Nonempty) ∧
    ∀ A ∈ groups, ∀ B ∈ groups, A ≠ B →
      Disjoint A B ∧
        ((∀ i ∈ A, ∀ j ∈ B, ∀ a b, z i a < z j b) ∨
          (∀ i ∈ A, ∀ j ∈ B, ∀ a b, z j b < z i a))

variable [Fintype I]

/-- Four columns of contacts in a common order within each group. The
different groups are separated on these four chosen contacts per detour.
A detour's unused contacts need not be in its chosen interval. -/
def FourGroups (z : I → Fin t → ℕ) (L : ℕ) (groups : Finset (Finset I)) : Prop :=
  ∃ choose : I → Fin 4 → Fin t,
    Ordered (fun i a => z i (choose i a)) groups ∧
      Fintype.card I ≤ L * t^4 * ∑ A ∈ groups, A.card ∧
      ∀ A ∈ groups, ∀ i ∈ A, ∀ j ∈ A, ∀ a b, a < b →
        z i (choose i a) < z j (choose j b)

/-- Put each triple in increasing order. Within each group there is a
single cut separating the singleton contacts from the other two. -/
def ThreeGroups (z : I → Fin 3 → ℕ) (L : ℕ) (groups : Finset (Finset I)) : Prop :=
  Ordered z groups ∧ Fintype.card I ≤ 2 * L * ∑ A ∈ groups, A.card ∧
    ∀ A ∈ groups, ∃ choose : I → Equiv.Perm (Fin 3),
      let X := fun i a => z i (choose i a)
      (∀ i ∈ A, X i 0 < X i 1 ∧ X i 1 < X i 2) ∧
        ((∀ i ∈ A, ∀ j ∈ A, X i 1 < X j 2) ∨
          (∀ i ∈ A, ∀ j ∈ A, X i 0 < X j 1))

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Common tools for selecting groups of detours

We first replace the contact coordinates by their ranks. A retained class
of rows shares a signature (depth and child indices, or depth and split
direction). Within the class, grouping by the parent interval gives the
required separation.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

variable {I : Type*} {r : ℕ}

namespace Blocks

/-- Number of the interval of width `b^k` containing coordinate `x`. -/
def cell (b k x : ℕ) : ℕ := x / b^k

@[simp] theorem cell_zero (b x : ℕ) : cell b 0 x = x := by simp [cell]

theorem cell_succ (b k x : ℕ) : cell b (k + 1) x = cell b k x / b := by
  rw [cell, cell, pow_succ, Nat.div_div_eq_div_mul]

theorem cell_mono (b k : ℕ) : Monotone (cell b k) :=
  fun _ _ h => Nat.div_le_div_right h

theorem lt_of_cell_lt {b k x y : ℕ} (h : cell b k x < cell b k y) : x < y :=
  lt_of_not_ge fun hy => h.not_ge (cell_mono b k hy)

variable [Fintype I]

/-- Compress the ordered coordinates to integers below `n`, preserving
strict comparisons across rows. -/
theorem compress (z : I → Fin r → ℕ)
    (inj : Function.Injective (fun x : I × Fin r => z x.1 x.2))
    {n : ℕ} (bound : Fintype.card I * r ≤ n) :
    ∃ c : I → Fin r → ℕ, (∀ i a, c i a < n) ∧
      (∀ i, Function.Injective (c i)) ∧
      ∀ i j a b, c i a < c j b → z i a < z j b := by
  let f := fun x : I × Fin r => z x.1 x.2
  let B := fun x : I × Fin r => univ.filter fun y => f y < f x
  have hmon (x y : I × Fin r) (h : f x ≤ f y) : B x ⊆ B y := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp ha).2 h⟩
  have hstrict (x y : I × Fin r) (h : f x < f y) : (B x).card < (B y).card := by
    apply card_lt_card
    refine ⟨hmon x y h.le, fun hs => ?_⟩
    have hx : x ∈ B x := hs (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact lt_irrefl _ (mem_filter.mp hx).2
  refine ⟨fun i a => (B (i, a)).card, ?_, ?_, ?_⟩
  · intro i a
    have hs : B (i, a) ⊂ univ := by
      refine ⟨subset_univ _, fun hs => ?_⟩
      have h : (i, a) ∈ B (i, a) := hs (mem_univ _)
      exact lt_irrefl _ (mem_filter.mp h).2
    have hc := card_lt_card hs
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.trans_le bound
  · intro i a b h
    rcases lt_trichotomy (f (i, a)) (f (i, b)) with hab | hab | hab
    · exact ((hstrict _ _ hab).ne h).elim
    · exact congrArg Prod.snd (inj (a₁ := (i, a)) (a₂ := (i, b)) hab)
    · exact ((hstrict _ _ hab).ne h.symm).elim
  · intro i j a b h
    exact lt_of_not_ge fun he => h.not_ge (card_le_card (hmon (j, b) (i, a) he))

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

private theorem common_signature (code : I → C) :
    ∃ T : Finset I, Fintype.card I ≤ Fintype.card C * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, code i = code j := by
  let fiber := fun c => univ.filter fun i => code i = c
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun a => (fiber a).card) univ_nonempty
  refine ⟨fiber c, ?_, fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  calc
    _ = (univ : Finset I).card := card_univ.symm
    _ = ∑ a, (fiber a).card := card_eq_sum_card_fiberwise (f := code)
      (fun i _ => mem_univ (code i))
    _ ≤ ∑ _a : C, (fiber c).card := sum_le_sum hc
    _ = _ := by simp

/-- Retain a common code, then form a group for each occupied parent.
The comparison hypothesis is only needed for rows with the same code. -/
theorem collect [DecidableEq I] (z : I → Fin r → ℕ) (code : I → C) (parent : I → ℕ)
    (sep : ∀ i j, code i = code j → parent i < parent j → ∀ a b, z i a < z j b) :
    ∃ groups : Finset (Finset I), Ordered z groups ∧
      Fintype.card I ≤ Fintype.card C * ∑ A ∈ groups, A.card ∧
      ∀ A ∈ groups, ∀ i ∈ A, ∀ j ∈ A, code i = code j ∧ parent i = parent j := by
  obtain ⟨T, hT, equal⟩ := common_signature code
  let fiber := fun u => T.filter fun i => parent i = u
  let groups := (T.image parent).image fiber
  have mem (A) (hA : A ∈ groups) : ∃ u ∈ T.image parent, fiber u = A := mem_image.mp hA
  have left (u i) (hi : i ∈ fiber u) : i ∈ T := (mem_filter.mp hi).1
  have key (u i) (hi : i ∈ fiber u) : parent i = u := (mem_filter.mp hi).2
  refine ⟨groups, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨u, hu, rfl⟩ := mem A hA
    obtain ⟨i, hi, hiu⟩ := mem_image.mp hu
    exact ⟨i, mem_filter.mpr ⟨hi, hiu⟩⟩
  · intro A hA B hB hne
    obtain ⟨u, _, rfl⟩ := mem A hA
    obtain ⟨v, _, rfl⟩ := mem B hB
    have hn : u ≠ v := fun h => hne (congrArg fiber h)
    constructor
    · exact disjoint_left.mpr fun i hi hj => hn ((key _ _ hi).symm.trans (key _ _ hj))
    rcases lt_or_gt_of_ne hn with h | h
    · left
      intro i hi j hj
      exact sep i j (equal i (left _ _ hi) j (left _ _ hj)) (by rw [key _ _ hi, key _ _ hj]; exact h)
    · right
      intro i hi j hj a b
      exact sep j i (equal j (left _ _ hj) i (left _ _ hi)) (by rw [key _ _ hi, key _ _ hj]; exact h) b a
  · have sub : T ⊆ groups.biUnion id := by
      intro i hi
      exact mem_biUnion.mpr ⟨fiber (parent i),
        mem_image_of_mem _ (mem_image_of_mem _ hi), mem_filter.mpr ⟨hi, rfl⟩⟩
    exact hT.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  · intro A hA i hi j hj
    obtain ⟨u, _, rfl⟩ := mem A hA
    exact ⟨equal i (left _ _ hi) j (left _ _ hj), (key _ _ hi).trans (key _ _ hj).symm⟩

end Blocks
end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Four ordered contacts from many contacts

Among the occupied cells on two consecutive levels some parent has four
occupied children. Otherwise the number of occupied cells would grow by
a factor at most three per level. Retain the rows whose chosen parents have
the same depth and whose four children have the same offsets.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset Blocks

variable {t L : ℕ}

private theorem four_children (f : Fin t → ℕ) (inj : Function.Injective f)
    (hf : ∀ a, f a < t^L) (large : 3^L < t) :
    ∃ k : Fin L, ∃ n : ℕ,
      4 ≤ ((univ.image fun a => cell t k (f a)).filter fun u => u / t = n).card := by
  let D := fun k => univ.image fun a => cell t k (f a)
  have hleaf : (D 0).card = t := by
    simp only [D, cell_zero, card_image_of_injective _ inj, card_fin]
  have hroot : (D L).card ≤ 1 := by
    have h : D L ⊆ {0} := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact mem_singleton.mpr (Nat.div_eq_of_lt (hf a))
    exact (card_le_card h).trans_eq (card_singleton _)
  by_contra! fail
  have hstep (k) (hk : k < L) : (D k).card ≤ (D (k+1)).card * 3 := by
    calc
      _ = ∑ n ∈ D (k+1), ((D k).filter fun u => u / t = n).card := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨a, mem_univ _, cell_succ t k (f a)⟩
      _ ≤ ∑ _n ∈ D (k+1), 3 := by
        apply sum_le_sum
        intro n _
        exact Nat.le_of_lt_succ (fail ⟨k, hk⟩ n)
      _ = _ := by simp
  have hcount (k) (hk : k ≤ L) : t ≤ (D k).card * 3^k := by
    induction k with
    | zero => simp [hleaf]
    | succ k ih =>
      calc
        _ ≤ (D k).card * 3^k := ih (by omega)
        _ ≤ (D (k+1)).card * 3 * 3^k := Nat.mul_le_mul_right _ (hstep k hk)
        _ = _ := by ring
  have h := (hcount L le_rfl).trans (Nat.mul_le_mul_right _ hroot)
  exact large.not_ge (by simpa using h)

private theorem choose_four (f : Fin t → ℕ) (inj : Function.Injective f)
    (hf : ∀ a, f a < t^L) (large : 3^L < t) :
    ∃ (k : Fin L) (n : ℕ) (pick : Fin 4 → Fin t),
      (∀ a, cell t k (f (pick a)) / t = n) ∧
        StrictMono (fun a => cell t k (f (pick a))) := by
  obtain ⟨k, n, hn⟩ := four_children f inj hf large
  obtain ⟨D, hD, card⟩ := exists_subset_card_eq hn
  let u := D.orderEmbOfFin card
  have mem (a : Fin 4) := mem_filter.mp (hD (orderEmbOfFin_mem D card a))
  have lift (a : Fin 4) : ∃ b : Fin t, cell t k (f b) = u a := by
    obtain ⟨b, _, h⟩ := mem_image.mp (mem a).1
    exact ⟨b, h⟩
  choose pick hp using lift
  refine ⟨k, n, pick, fun a => ?_, ?_⟩
  · rw [hp]
    exact (mem a).2
  · intro a b hab
    simpa only [hp] using (show u a < u b from u.strictMono hab)

/-- Select four columns on each retained detour, losing a factor at most
`L * t^4`. Different groups are ordered even across different columns. -/
theorem four_groups {I : Type*} [Fintype I] [DecidableEq I] (z : I → Fin t → ℕ)
    (inj : Function.Injective (fun x : I × Fin t => z x.1 x.2))
    (hL : 2 ≤ L) (ht : 2 ≤ t) (size : Fintype.card I * t ≤ t^L)
    (large : 3^L < t) :
    ∃ groups, FourGroups z L groups := by
  obtain ⟨c, hc, cinj, order⟩ := compress z inj size
  choose k parent pick hparent hmono using fun i => choose_four (c i) (cinj i) (hc i) large
  have hpos : 0 < t := by omega
  let : NeZero L := ⟨by omega⟩
  let : NeZero t := ⟨by omega⟩
  let child (i : I) (a : Fin 4) := cell t (k i) (c i (pick i a))
  let code (i : I) : Fin L × (Fin 4 → Fin t) :=
    (k i, fun a => ⟨child i a % t, Nat.mod_lt _ hpos⟩)
  let f (i : I) (a : Fin 4) := z i (pick i a)
  have cmp (i j : I) (h : code i = code j) (a b : Fin 4)
      (hch : child i a < child j b) : f i a < f j b := by
    have hk : k i = k j := congrArg Prod.fst h
    unfold child at hch
    rw [← hk] at hch
    exact order _ _ _ _ (lt_of_cell_lt hch)
  have sep (i j : I) (h : code i = code j) (hu : parent i < parent j)
      (a b : Fin 4) : f i a < f j b := by
    apply cmp i j h
    apply lt_of_not_ge
    intro hle
    have hd : child j b / t ≤ child i a / t := Nat.div_le_div_right hle
    rw [show child j b / t = parent j from hparent j b,
      show child i a / t = parent i from hparent i a] at hd
    exact hu.not_ge hd
  obtain ⟨groups, h₁, h₂, h₃⟩ := collect f code parent sep
  refine ⟨groups, pick, h₁, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using h₂
  · intro A hA i hi j hj a b hab
    obtain ⟨h, hp⟩ := h₃ A hA i hi j hj
    have hmod : child i b % t = child j b % t := congrArg (fun u => (u.2 b).val) h
    have hdiv : child i b / t = child j b / t :=
      (hparent i b).trans (hp.trans (hparent j b).symm)
    have he : child i b = child j b := by
      calc
        _ = t * (child i b / t) + child i b % t := (Nat.div_add_mod _ _).symm
        _ = _ := by rw [hdiv, hmod, Nat.div_add_mod]
    exact cmp i j h a b ((hmono i hab).trans_eq he)

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Sorting two words on a common set of labels

Take exactly `n*d` labels, sort them independently in the two given orders,
and place them on the two word rails. Pair positions carrying the same
label. The resulting involution exchanges the rails. The labels on a given
rail respect its physical order.
-/

namespace LargeTransversals.Upper.Rail.WordEncoding

open Finset Sparse

variable {n d : ℕ} {I X : Type} {l r : I → ℕ}

/-- Coordinate function on the given side. -/
def orderAt (l r : I → ℕ) (s : Bool) : I → ℕ := if s then r else l

/-- Matching and labels used to apply the exact word theorem. -/
structure Sorted (l r : I → ℕ) (n d : ℕ) where
  pair : Position n d → Position n d
  invol : Function.Involutive pair
  flip : ∀ x, (pair x).1.1 ≠ x.1.1
  tag : Position n d → I
  same : ∀ x, tag (pair x) = tag x
  strict : ∀ s, ∀ x y, x.1.1 = s → y.1.1 = s →
    index x < index y → orderAt l r s (tag x) < orderAt l r s (tag y)

private def slot (x : Position n d) : Fin (n*d) := finProdFinEquiv (x.1.2, x.2)

private def place (s : Bool) (a : Fin (n*d)) : Position n d :=
  let ij := finProdFinEquiv.symm a
  ((s, ij.1), ij.2)

private theorem slot_val (x : Position n d) : (slot x).val = index x := by
  change x.2.val + d * x.1.2.val = x.1.2.val * d + x.2.val
  rw [Nat.add_comm, Nat.mul_comm d]

private theorem slot_place (s : Bool) (a : Fin (n*d)) : slot (place s a) = a :=
  finProdFinEquiv.apply_symm_apply a

private theorem place_slot (x : Position n d) : place x.1.1 (slot x) = x := by
  simp only [place, slot, Equiv.symm_apply_apply]

private def across (e : Bool → Fin (n*d) ≃ X) (x : Position n d) : Position n d :=
  place (!x.1.1) ((e (!x.1.1)).symm (e x.1.1 (slot x)))

private theorem across_side (e : Bool → Fin (n*d) ≃ X) (x : Position n d) :
    (across e x).1.1 = !x.1.1 := rfl

private theorem across_back (e : Bool → Fin (n*d) ≃ X) :
    Function.Involutive (across (n := n) (d := d) e) := by
  intro x
  rw [across, across_side]
  simp only [across, slot_place, Equiv.apply_symm_apply, Bool.not_not,
    Equiv.symm_apply_apply, place_slot]

/-- Sorting gives a monotone bijection from the physical positions on
each rail to the fixed subset of labels. -/
theorem sorted [Fintype I] (l r : I → ℕ) (il : Function.Injective l)
    (ir : Function.Injective r) (size : n*d ≤ Fintype.card I) :
    Nonempty (Sorted l r n d) := by
  classical
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq
    (show n*d ≤ (univ : Finset I).card by rwa [card_univ])
  let u : Fin (n*d) ≃ T := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
  let f (s : Bool) (j : Fin (n*d)) := orderAt l r s (u j).val
  let e (s : Bool) := (Tuple.sort (f s)).trans u
  have inj (s : Bool) : Function.Injective (f s) := by
    have hs : Function.Injective (orderAt l r s) := by cases s; exact il; exact ir
    exact fun _ _ h => u.injective (Subtype.ext (hs h))
  have increasing (s : Bool) :
      StrictMono (fun j => orderAt l r s (e s j).val) :=
    (Tuple.monotone_sort (f s)).strictMono_of_injective
      ((inj s).comp (Tuple.sort (f s)).injective)
  refine ⟨{
    pair := across e
    invol := across_back e
    flip := fun x => by rw [across_side]; cases x.1.1 <;> decide
    tag := fun x => (e x.1.1 (slot x)).val
    same := ?_
    strict := ?_
  }⟩
  · intro x
    rw [across_side]
    simp only [across, slot_place, Equiv.apply_symm_apply]
  · intro s x y hx hy h
    rw [hx, hy]
    exact increasing s (show slot x < slot y from by
      rw [Fin.lt_def, slot_val, slot_val]
      exact h)

theorem Sorted.injective (a : Sorted l r n d) (F : Finset (Position n d)) (s : Bool) :
    Set.InjOn a.tag (rail F s : Set (Position n d)) := by
  intro x hx y hy he
  have h₁ := (mem_rail.mp hx).2
  have h₂ := (mem_rail.mp hy).2
  rcases lt_trichotomy (index x) (index y) with h | h | h
  · exact ((a.strict s x y h₁ h₂ h).ne (congrArg _ he)).elim
  · exact index_inj (h₁.trans h₂.symm) h
  · exact ((a.strict s y x h₂ h₁ h).ne (congrArg _ he.symm)).elim

end LargeTransversals.Upper.Rail.WordEncoding

end

section

/-!
# Opening one horizontal pairing

In an ordinary pairing remove the first two positions. In a wrapped pairing
remove the first and the last. The other rail supplies evenness of the total
colour count. Thus a colouring of the remaining pairs extends to the original
pairing with an appropriate initial colour.
-/

namespace LargeTransversals.Upper.Rail.WordOpening

open Finset

variable {I : Type} [DecidableEq I] {S : Finset I} {u v : I} {z : I → ℕ}

private theorem erase_before (S : Finset I) (u : I) (z : I → ℕ) (k : ℕ) :
    before (S.erase u) z k = (before S z k).erase u := by
  ext i
  simp only [mem_before, mem_erase, and_assoc]

private theorem erase_card (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) :
    ((S.erase u).erase v).card + 2 = S.card := by
  have hv' : v ∈ S.erase u := mem_erase.mpr ⟨ne.symm, hv⟩
  have e₁ := card_erase_add_one hu
  have e₂ := card_erase_add_one hv'
  omega

omit [DecidableEq I] in
private theorem before_short (first : ∀ i ∈ S, z u ≤ z i) {k : ℕ}
    (h : ¬ z u < k) : before S z k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi, hlt⟩ := mem_before.mp hi
  exact h ((first i hi).trans_lt hlt)

/-- Recover a wrapped pairing from the pairs strictly between the two free
ends. An odd prefix contains the first end and omits the last one. -/
private theorem wrapped (even : S.card % 2 = 0) (hu : u ∈ S)
    (first : ∀ i ∈ S, z u ≤ z i) (last : ∀ i ∈ S, z i ≤ z v)
    {c : I → Prop} (tot : count S c % 2 = 0)
    (pair : Paired ((S.erase u).erase v) z c) :
    Phase S z True c := by
  refine ⟨tot, c u, ?_⟩
  intro k odd
  rw [bit_pos trivial] at odd
  have hu' : u ∈ before S z k := by
    apply mem_before.mpr
    refine ⟨hu, ?_⟩
    by_contra h
    rw [before_short first h, card_empty] at odd
    omega
  have hv' : v ∉ before S z k := by
    intro h
    have hfull := before_all S z k (fun i hi => (last i hi).trans_lt (mem_before.mp h).2)
    rw [hfull] at odd
    omega
  have hrem : before ((S.erase u).erase v) z k = (before S z k).erase u := by
    rw [erase_before, erase_before, erase_eq_of_notMem (fun h => hv' (mem_erase.mp h).2)]
  have hcard := card_erase_add_one hu'
  have inner := pair k (by rw [hrem]; omega)
  rw [hrem] at inner
  have eq : count (before S z k) c = bit (c u) + count ((before S z k).erase u) c := by
    rw [← count_insert (notMem_erase u _) c, insert_erase hu']
  omega

/-- Recover the first pair from the parity of the full set and that of the
remaining pairs. Every nonempty even prefix contains both free ends. -/
private theorem ordinary (even : S.card % 2 = 0) (hu : u ∈ S) (hv : v ∈ S)
    (ne : u ≠ v) (first : ∀ i ∈ S, z u ≤ z i)
    (second : ∀ i ∈ S.erase u, z v ≤ z i)
    {c : I → Prop} (tot : count S c % 2 = 0)
    (pair : Paired ((S.erase u).erase v) z c) :
    Phase S z False c := by
  have hcard := erase_card hu hv ne
  have inner := pair.even (by omega)
  have balance := count_erase_two hu hv ne c
  apply Paired.phase _ even
  intro k hpre
  by_cases h : z u < k
  · have hu' : u ∈ before S z k := mem_before.mpr ⟨hu, h⟩
    have hv' : v ∈ before S z k := by
      have hsz := card_erase_add_one hu'
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((before S z k).erase u).card by omega)
      obtain ⟨hne, hin⟩ := mem_erase.mp hx
      obtain ⟨hS, hl⟩ := mem_before.mp hin
      exact mem_before.mpr ⟨hv, (second _ (mem_erase.mpr ⟨hne, hS⟩)).trans_lt hl⟩
    have hp := erase_card hu' hv' ne
    have good := pair k (by rw [erase_before, erase_before]; omega)
    rw [erase_before, erase_before] at good
    rw [count_erase_two hu' hv' ne c]
    omega
  · rw [before_short first h, count_empty]

/-- Choose the two free ends independently of the colouring. -/
theorem open_pair (S : Finset I) (z : I → ℕ) (first : Prop)
    (even : S.card % 2 = 0) (big : 1 < S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∀ c : I → Prop, count S c % 2 = 0 →
        Paired ((S.erase u).erase v) z c → Phase S z first c := by
  obtain ⟨u, hu, low⟩ := exists_min_image S z (card_pos.mp (by omega))
  have he := card_erase_add_one hu
  have nonempty : (S.erase u).Nonempty := card_pos.mp (by omega)
  by_cases wrapped' : first
  · obtain ⟨v, hv, high⟩ := exists_max_image _ z nonempty
    obtain ⟨ne, hv'⟩ := mem_erase.mp hv
    have last (i : I) (hi : i ∈ S) : z i ≤ z v := by
      by_cases h : i = u
      · subst i
        exact low _ hv'
      exact high i (mem_erase.mpr ⟨h, hi⟩)
    rw [eq_true wrapped']
    exact ⟨u, hu, v, hv', ne.symm, fun _ => wrapped even hu low last⟩
  · obtain ⟨v, hv, next⟩ := exists_min_image _ z nonempty
    obtain ⟨ne, hv'⟩ := mem_erase.mp hv
    rw [eq_false wrapped']
    exact ⟨u, hu, v, hv', ne.symm, fun _ => ordinary even hu hv' ne.symm low next⟩

end LargeTransversals.Upper.Rail.WordOpening

end

section

/-!
# Moving pairing conditions between ordered sets

A strictly order-preserving injection maps every finite prefix to a prefix
of the image. Its cardinality and colour count are unchanged. Hence the
phase test pulls back along the map.
-/

namespace LargeTransversals.Upper.Rail.WordOpening

open Finset

variable {I A : Type} [DecidableEq I] {T : Finset A}
    {tag : A → I} {z : A → ℕ} {l : I → ℕ} {first : Prop}

private theorem prefix_image
    (inc : ∀ x ∈ T, ∀ y ∈ T, z x < z y → l (tag x) < l (tag y)) (k : ℕ) :
    ∃ b : ℕ, before (T.image tag) l b = (before T z k).image tag := by
  rcases (before T z k).eq_empty_or_nonempty with h | h
  · exact ⟨0, by ext; simp [h]⟩
  obtain ⟨x, hx, top⟩ := exists_max_image _ (fun a => l (tag a)) h
  obtain ⟨xT, xk⟩ := mem_before.mp hx
  refine ⟨l (tag x) + 1, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨ht, hl⟩ := mem_before.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    have low : z y < k := by
      by_contra! le
      exact (inc x xT y hy (xk.trans_le le)).not_ge (Nat.le_of_lt_succ hl)
    exact mem_image.mpr ⟨y, mem_before.mpr ⟨hy, low⟩, rfl⟩
  · intro hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    exact mem_before.mpr
      ⟨mem_image_of_mem _ (mem_before.mp hy).1, Nat.lt_succ_of_le (top y hy)⟩

private theorem image_count (inj : Set.InjOn tag (T : Set A)) (c : I → Prop) :
    count (T.image tag) c = count T (fun x => c (tag x)) := by
  rw [count, sum_image inj]
  rfl

theorem phase_of_image (inj : Set.InjOn tag (T : Set A))
    (inc : ∀ x ∈ T, ∀ y ∈ T, z x < z y → l (tag x) < l (tag y)) {c : I → Prop}
    (h : Phase (T.image tag) l first c) : Phase T z first (fun a => c (tag a)) := by
  obtain ⟨total, start, pairs⟩ := h
  rw [image_count inj] at total
  refine ⟨total, start, ?_⟩
  intro k even
  obtain ⟨b, hb⟩ := prefix_image inc k
  have inj' : Set.InjOn tag (before T z k : Set A) :=
    fun _ hx _ hy => inj (mem_before.mp hx).1 (mem_before.mp hy).1
  specialize pairs b
  rw [hb, card_image_of_injOn inj', image_count inj'] at pairs
  exact pairs even

end LargeTransversals.Upper.Rail.WordOpening

end

section

/-!
# From a closed word to a chain of matching edges

Each selected label occurs once on each rail. The parity of the right rail
therefore supplies the total colour parity needed when opening the left
rail. The resulting chain has half as many labels as the selected word has
positions.
-/

namespace LargeTransversals.Upper.Rail

open Finset Sparse WordOpening WordEncoding

namespace WordEncoding.Sorted

variable {I : Type} [DecidableEq I] {l r : I → ℕ} {n d J t : ℕ}
    (e : Sorted l r n d) (w : Word e.pair J t)

/-- The selected labels. -/
def labels : Finset I := w.F.image e.tag

theorem image_rail (s : Bool) : (rail w.F s).image e.tag = e.labels w := by
  refine Subset.antisymm (image_subset_image (filter_subset _ _)) ?_
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  by_cases h : x.1.1 = s
  · exact mem_image.mpr ⟨x, mem_rail.mpr ⟨hx, h⟩, rfl⟩
  have h' : (e.pair x).1.1 = s := by
    have flip := e.flip x
    have b (a b c : Bool) (ha : a ≠ b) (hb : b ≠ c) : a = c := by
      cases a <;> cases b <;> cases c <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim
    exact b _ _ _ flip h
  exact mem_image.mpr ⟨e.pair x, mem_rail.mpr ⟨w.closed x hx, h'⟩, e.same x⟩

theorem card_rail (s : Bool) : (rail w.F s).card = (e.labels w).card := by
  rw [← e.image_rail w s, card_image_of_injOn (e.injective w.F s)]

theorem card_word : w.F.card = 2 * (e.labels w).card := by
  have he : w.F = rail w.F false ∪ rail w.F true := by
    ext x
    simp only [mem_union, mem_rail]
    cases x.1.1 <;> simp
  have hd : Disjoint (rail w.F false) (rail w.F true) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      Bool.false_ne_true ((mem_rail.mp h₁).2.symm.trans (mem_rail.mp h₂).2)
  rw [he, card_union_of_disjoint hd, e.card_rail w, e.card_rail w, two_mul]

theorem read_phase (s : Bool) {start : Prop} {c : I → Prop}
    (h : Phase (e.labels w) (orderAt l r s) start c) :
    Phase (rail w.F s) index start (fun x => c (e.tag x)) := by
  rw [← e.image_rail w s] at h
  exact phase_of_image (e.injective w.F s)
    (fun x hx y hy => e.strict s x y (mem_rail.mp hx).2 (mem_rail.mp hy).2) h

theorem chain : Chain l r (e.labels w) := by
  have even : (e.labels w).card % 2 = 0 := (e.card_rail w false) ▸ w.even
  rcases le_or_gt (e.labels w).card 1 with tiny | big
  · exact Or.inl tiny
  obtain ⟨u, hu, v, hv, ne, lift⟩ := open_pair (e.labels w) l w.wrap even big
  refine Or.inr ⟨even, u, hu, v, hv, ne, ?_⟩
  intro c left right
  have hl := lift c (right.even even) left
  have hr := right.phase even
  have match_colour : Matches e.pair w.F (fun x => c (e.tag x)) :=
    fun x _ => (congrArg c (e.same x).symm).to_iff
  have all := w.join _ match_colour (e.read_phase w false hl) (e.read_phase w true hr)
  intro i hi j hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  exact all x hx y hy

end WordEncoding.Sorted

/-- Apply the exact matching theorem after sorting a subset in the two
given orders, then open the resulting cyclic pairing. -/
theorem powers_of_words (h : Words) : PowerChains := by
  intro J t n L hJ ht hm hL depth time I inst dec l r il ir size
  obtain ⟨e⟩ := sorted (n := n) (d := t^(2*J)) l r il ir (hm.trans_le size)
  obtain ⟨w⟩ := h J t n L hJ ht hm hL depth time e.pair e.invol e.flip
  refine ⟨e.labels w, e.chain w, ?_⟩
  calc
    _ = n * t^(2*J) := hm.symm
    _ ≤ 128 * t^(14*J) * w.F.card := w.gain
    _ = _ := by rw [e.card_word w]; ring

end LargeTransversals.Upper.Rail

end

section

/-!
# Dyadic parameter choice for the two-rail bound

Only powers of two are needed for the parameter `t`: take
`r = floor(log_{2^(J²)} m)` and `t = 2^r`. The next admissible
power is larger than `m` by at most a constant factor in the estimates.
The depth of the binary splitting tree can then be read off exactly.
-/

namespace LargeTransversals.Upper.Rail.ChainScale

private theorem fourth_le_two_pow {r : ℕ} (hr : 16 ≤ r) : r^4 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (8 : ℕ)^4)
    calc
      _ = (8 * (r+1))^4 := (mul_pow _ _ _).symm
      _ ≤ (9*r)^4 := Nat.pow_le_pow_left (by omega) 4
      _ = 9^4 * r^4 := mul_pow _ _ _
      _ ≤ (8^4 * 2) * 2^r := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ]; ring

private def timeCost (H : ℕ) : ℕ := 4 * (16*H)^2 * (2*(H+3)+2)

private theorem adequate_time {r H L : ℕ} (hr : 16 ≤ r) (h : L ≤ H*r)
    (big : timeCost H ≤ r) : 4 * (16*L)^2 * (2*(L+3)+2) ≤ 2^r := by
  calc
    _ ≤ 4 * (16*(H*r))^2 * ((2*(H+3)+2)*r) := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)
      · nlinarith
    _ = timeCost H * r^3 := by unfold timeCost; ring
    _ ≤ r * r^3 := Nat.mul_le_mul_right _ big
    _ = r^4 := by ring
    _ ≤ _ := fourth_le_two_pow hr

/-- The hypotheses for the exact chain theorem, together with both
comparisons between the original size and the retained power. -/
structure Valid (J m t n L : ℕ) : Prop where
  large : 16 + J^2 ≤ t
  exact_size : n*t^(2*J) = t^(J^2)
  positive : 1 ≤ L
  depth : 2*n ≤ 2^L
  time : 4*(16*L)^2*(2*(L+3)+2) ≤ t
  lower : t^(J^2) ≤ m
  upper : m ≤ 2^(J^2) * t^(J^2)

/-- The power scale is available above a threshold depending only on `J`. -/
theorem valid {J : ℕ} (hJ : 32 ≤ J) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ t n L, Valid J m t n L := by
  let H := J^2 + 1
  let R := 16 + J^2 + timeCost H
  let B := 2^(J^2)
  have hB : 1 < B := Nat.one_lt_pow (by positivity : J^2 ≠ 0) (by decide)
  refine ⟨B^R, ?_⟩
  intro m hm
  have hmpos : 0 < m := (pow_pos (zero_lt_one.trans hB) R).trans_le hm
  let r := Nat.log B m
  let t := 2^r
  let n := t^(J^2 - 2*J)
  let L := r*(J^2) + 1
  have hr : R ≤ r := Nat.le_log_of_pow_le hB hm
  have hr' : 16 + J^2 ≤ r := (Nat.le_add_right _ _).trans hr
  have hg : timeCost H ≤ r := (Nat.le_add_left _ _).trans hr
  have hl : L ≤ H*r := by unfold L H; nlinarith
  have htp : 0 < t := by unfold t; positivity
  have hpow : t^(J^2) = B^r := by
    unfold t B
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r]
  have hex : n*t^(2*J) = t^(J^2) := by
    unfold n
    rw [← pow_add, Nat.sub_add_cancel (show 2*J ≤ J^2 by nlinarith)]
  refine ⟨t, n, L, hr'.trans Nat.lt_two_pow_self.le, hex, ?_, ?_,
    adequate_time (by omega : 16 ≤ r) hl hg, ?_, ?_⟩
  · unfold L
    omega
  · have hnb : n ≤ t^(J^2) :=
      (Nat.le_mul_of_pos_right _ (pow_pos htp _)).trans_eq hex
    calc
      _ ≤ 2*t^(J^2) := Nat.mul_le_mul_left _ hnb
      _ = 2^L := by unfold L t; rw [← pow_mul, pow_succ' (2 : ℕ) (r * J^2)]
  · rw [hpow]
    exact Nat.pow_log_le_self B hmpos.ne'
  · rw [hpow]
    have hu : m < B^(r+1) := Nat.lt_pow_succ_log_self hB m
    rw [pow_succ'] at hu
    exact hu.le

end LargeTransversals.Upper.Rail.ChainScale

end

section

/-!
# Uniform two-rail chains

The exact theorem loses a factor of `256 * t^(14J)`. Choose `J` so that
`14J ≤ δ J²`, then pay the power loss out of the ambient bound `N^δ`.
The rounding loss and the bounded cases enter only into the constant.
-/

namespace LargeTransversals.Upper.Rail

open Finset Real

namespace ChainScale

private theorem choose_J {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 32 ≤ J ∧ ((14*J : ℕ) : ℝ) ≤ ((J^2 : ℕ) : ℝ) * δ := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 32 (14 / δ))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hJ
  have lower : 32 < J := by exact_mod_cast h₁
  refine ⟨J, lower.le, ?_⟩
  push_cast
  have h := (div_lt_iff₀ hδ).mp h₂
  nlinarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) J)]

private theorem loss {δ : ℝ} {J t N : ℕ} (hδ : 0 < δ) (ht : 1 ≤ t)
    (h : ((14*J : ℕ) : ℝ) ≤ ((J^2 : ℕ) : ℝ) * δ)
    (hn : t^(J^2) ≤ N) : (t : ℝ)^(14*J) ≤ (N : ℝ)^δ := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (t : ℝ)^(J^2) ≤ N := by exact_mod_cast hn
  calc
    _ = (t : ℝ)^((14*J : ℕ) : ℝ) := (rpow_natCast _ _).symm
    _ ≤ (t : ℝ)^(((J^2 : ℕ) : ℝ) * δ) := rpow_le_rpow_of_exponent_le ht' h
    _ = ((t : ℝ)^(J^2))^δ := rpow_natCast_mul (Nat.cast_nonneg _) _ _
    _ ≤ _ := rpow_le_rpow (by positivity) hn' hδ.le

private theorem uniform (powers : PowerChains) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} (l r : I → ℕ),
      Function.Injective l → Function.Injective r → Fintype.card I ≤ N →
      ∃ S : Finset I, Chain l r S ∧
        (Fintype.card I : ℝ) ≤ (N : ℝ)^δ * S.card * C := by
  obtain ⟨J, hJ, hpow⟩ := choose_J hδ
  obtain ⟨M, hM⟩ := valid hJ
  let C : ℕ := M + 2^(J^2)*256 + 1
  have hc : 1 ≤ C := by unfold C; omega
  refine ⟨C, hc, ?_⟩
  intro I _ _ N l r il ir bound
  rcases le_or_gt M (Fintype.card I) with big | small
  · obtain ⟨t, n, L, q⟩ := hM _ big
    obtain ⟨S, hS, score⟩ := powers J t n L hJ q.large q.exact_size q.positive q.depth q.time
      l r il ir q.lower
    have k : Fintype.card I ≤ t^(14*J) * S.card * C := by
      calc
        _ ≤ 2^(J^2) * t^(J^2) := q.upper
        _ ≤ 2^(J^2) * (256 * t^(14*J) * S.card) := Nat.mul_le_mul_left _ score
        _ = t^(14*J) * S.card * (2^(J^2)*256) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold C; omega)
    have hl := loss hδ (show 1 ≤ t by have := q.large; omega) hpow (q.lower.trans bound)
    refine ⟨S, hS, ?_⟩
    calc
      _ ≤ (t : ℝ)^(14*J) * S.card * C := by exact_mod_cast k
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rcases Nat.eq_zero_or_pos (Fintype.card I) with empty | pos
    · exact ⟨∅, Or.inl (by simp), by simp [empty]⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
    have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast pos.trans_le bound
    have h₂ : (Fintype.card I : ℝ) ≤ C := Nat.cast_le.mpr (by unfold C; omega)
    refine ⟨{i}, Or.inl (by simp), ?_⟩
    rw [card_singleton, Nat.cast_one, mul_one]
    exact h₂.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_rpow h₁ hδ.le))

end ChainScale

/-- Arbitrary-size version of the ordered chain theorem, including empty
families and arbitrary larger ambient size. -/
theorem chains_of_powers (powers : PowerChains) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Chains δ c := by
  obtain ⟨C, hC, hc⟩ := ChainScale.uniform powers hδ
  have h₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hp := zero_lt_one.trans_le h₁
  refine ⟨1 / (C : ℝ), by positivity, (div_le_iff₀ hp).mpr (by simpa using h₁), ?_⟩
  intro I _ _ N l r il ir bound
  obtain ⟨S, hS, size⟩ := hc l r il ir bound
  refine ⟨S, hS, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hp]
  exact size

end LargeTransversals.Upper.Rail

end

section

/-!
# Grouping triples by a binary split

For each triple follow the binary subdivision down to the level where the
first and last contacts separate. Record the level and the side containing
the middle contact. A common signature loses a factor at most twice the
depth of the tree.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset Blocks

variable {L : ℕ}

private theorem binary_split (x y : ℕ) (h : x < y) (hs : cell 2 L x = cell 2 L y) :
    ∃ k : Fin L, cell 2 k x < cell 2 k y ∧
      cell 2 k x / 2 = cell 2 k y / 2 := by
  induction L with
  | zero => exact (h.ne (by simpa using hs)).elim
  | succ L ih =>
    rcases (cell_mono 2 L h.le).eq_or_lt with he | hlt
    · obtain ⟨k, hk, hk'⟩ := ih he
      exact ⟨⟨k, by omega⟩, hk, hk'⟩
    · exact ⟨⟨L, by omega⟩, hlt, by simpa only [cell_succ] using hs⟩

/-- Group rows in triples, keeping entire rows. In each group the singleton
side of the first splitting cut is the same for all its members. -/
theorem three_groups {I : Type*} [Fintype I] [DecidableEq I] (z : I → Fin 3 → ℕ)
    (inj : Function.Injective (fun x : I × Fin 3 => z x.1 x.2))
    (hL : 2 ≤ L) (size : Fintype.card I * 3 ≤ 2^L) :
    ∃ groups, ThreeGroups z L groups := by
  obtain ⟨c, hc, cinj, order⟩ := compress z inj size
  let pick (i : I) := Tuple.sort (c i)
  let f (i : I) := c i ∘ pick i
  have hs (i : I) : StrictMono (f i) :=
    (Tuple.monotone_sort (c i)).strictMono_of_injective
      ((cinj i).comp (pick i).injective)
  have root (i : I) (a : Fin 3) : cell 2 L (f i a) = 0 :=
    Nat.div_eq_of_lt (hc i (pick i a))
  choose k hk eq using fun i =>
    binary_split (f i 0) (f i 2) (hs i (by decide)) ((root i 0).trans (root i 2).symm)
  let mid (i : I) (a : Fin 3) := cell 2 (k i) (f i a)
  let parent (i : I) := mid i 0 / 2
  let code (i : I) : Fin L × Bool := (k i, decide (mid i 1 = mid i 0))
  have ends (i : I) : mid i 0 = 2 * parent i ∧ mid i 2 = 2 * parent i + 1 := by
    have h : mid i 0 < mid i 2 := hk i
    have e : mid i 0 / 2 = mid i 2 / 2 := eq i
    unfold parent
    omega
  have loc (i : I) (a : Fin 3) :
      2 * parent i ≤ mid i a ∧ mid i a ≤ 2 * parent i + 1 := by
    rw [← (ends i).1, ← (ends i).2.trans (congrArg (· + 1) (ends i).1.symm)]
    have hm : Monotone (mid i) := (cell_mono 2 (k i)).comp (hs i).monotone
    exact ⟨hm (by omega), hm (by omega)⟩
  have sep (i j : I) (e : code i = code j) (h : parent i < parent j)
      (a b : Fin 3) : z i a < z j b := by
    have he : k i = k j := congrArg Prod.fst e
    obtain ⟨a, rfl⟩ := (pick i).surjective a
    obtain ⟨b, rfl⟩ := (pick j).surjective b
    have c₁ := (loc i a).2
    have c₂ := (loc j b).1
    have m : mid i a < mid j b := by omega
    unfold mid at m
    rw [← he] at m
    exact order _ _ _ _ (lt_of_cell_lt m)
  let : NeZero L := ⟨by omega⟩
  obtain ⟨groups, h₁, h₂, h₃⟩ := collect z code parent sep
  refine ⟨groups, h₁, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm L 2] using h₂
  intro A hA
  refine ⟨pick, ?_, ?_⟩
  · intro i _
    exact ⟨order _ _ _ _ (hs i (by decide : (0 : Fin 3) < 1)),
      order _ _ _ _ (hs i (by decide : (1 : Fin 3) < 2))⟩
  obtain ⟨i₀, hi₀⟩ := h₁.1 A hA
  have dir (i : I) (hi : i ∈ A) : (mid i 1 = mid i 0) ↔ (mid i₀ 1 = mid i₀ 0) := by
    have he := congrArg Prod.snd (h₃ A hA i hi i₀ hi₀).1
    simpa [code] using he
  have cmp (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) (a b : Fin 3)
      (h : mid i a < mid j b) : z i (pick i a) < z j (pick j b) := by
    have he : k i = k j := congrArg Prod.fst (h₃ A hA i hi j hj).1
    unfold mid at h
    rw [← he] at h
    exact order _ _ _ _ (lt_of_cell_lt h)
  by_cases h : mid i₀ 1 = mid i₀ 0
  · left
    intro i hi j hj
    apply cmp i hi j hj
    rw [(dir i hi).mpr h, (ends i).1, (ends j).2, (h₃ A hA i hi j hj).2]
    omega
  · right
    intro i hi j hj
    apply cmp i hi j hj
    have hm : mid j 1 ≠ mid j 0 := mt (dir j hj).mp h
    rw [(ends i).1, (h₃ A hA i hi j hj).2]
    have hl := (loc j 1).1
    have hj₀ := (ends j).1
    omega

end LargeTransversals.Upper.LocalLemma

end
