module

public import LongHoles.Collision
public import LongHoles.Lists
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Choose

/-!
# Short lists and representatives

The covering theorem is stated for any finite index type. The list at a coordinate
takes a tuple on the *other* coordinates, so it cannot read the entry being guessed.
-/

@[expose] public section

namespace LongHoles.Fibres

open Finset

variable {ι Q : Type*}

/-- Forget the entry at coordinate i. -/
def dropAt (i : ι) (x : ι → Q) : {j : ι // j ≠ i} → Q := fun j => x j

/-- Values of the entry at i on the line specified by the other entries. -/
noncomputable def line (F : Finset (ι → Q)) (i : ι) (a : {j : ι // j ≠ i} → Q) :
    Finset Q := by
  classical
  exact (F.filter fun x => dropAt i x = a).image (fun x => x i)

theorem mem_line {F : Finset (ι → Q)} {i : ι} {a : {j : ι // j ≠ i} → Q} {v : Q} :
    v ∈ line F i a ↔ ∃ x ∈ F, dropAt i x = a ∧ x i = v := by
  classical
  simp only [line, mem_image, mem_filter, and_assoc]

/-- Slicing at one coordinate preserves the line-size condition in all the others. -/
private theorem power_le_card (s : Finset ι) (F : Finset (ι → Q)) (hF : F.Nonempty)
    {l : ℝ} (hl : 0 ≤ l)
    (hwide : ∀ x ∈ F, ∀ i ∈ s, l ≤ ((line F i (dropAt i x)).card : ℝ)) :
    l ^ s.card ≤ (F.card : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    rw [card_empty, pow_zero]
    exact_mod_cast (show 1 ≤ F.card from card_pos.mpr hF)
  | @insert i s hi ih =>
    let values := F.image (fun x => x i)
    have hvalues : l ≤ (values.card : ℝ) := by
      obtain ⟨x, hx⟩ := hF
      refine le_trans (hwide x hx i (mem_insert_self ..)) ?_
      apply Nat.cast_le.mpr
      apply card_le_card
      intro v hv
      obtain ⟨y, hy, _, hyi⟩ := mem_line.mp hv
      exact mem_image.mpr ⟨y, hy, hyi⟩
    rw [card_insert_of_notMem hi, pow_succ]
    calc
      l ^ s.card * l ≤ l ^ s.card * (values.card : ℝ) :=
        mul_le_mul_of_nonneg_left hvalues (pow_nonneg hl _)
      _ = ∑ _v ∈ values, l ^ s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ values, ((F.filter (fun x => x i = v)).card : ℝ) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨y, hy, hyv⟩ := mem_image.mp hv
        apply ih _ ⟨y, mem_filter.mpr ⟨hy, hyv⟩⟩
        intro x hx j hj
        obtain ⟨hxF, hxv⟩ := mem_filter.mp hx
        refine le_trans (hwide x hxF j (mem_insert_of_mem hj)) ?_
        apply Nat.cast_le.mpr
        apply card_le_card
        intro u hu
        obtain ⟨z, hz, hzj, hzu⟩ := mem_line.mp hu
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        have hzi : z i = x i := congrFun hzj ⟨i, hij⟩
        exact mem_line.mpr ⟨z, mem_filter.mpr ⟨hz, hzi.trans hxv⟩, hzj, hzu⟩
      _ = (F.card : ℝ) := by
        rw [← Nat.cast_sum]
        exact congrArg (Nat.cast : ℕ → ℝ) (card_eq_sum_card_image (fun x => x i) F).symm

/-- A short list of possible values in each direction, indexed by the other entries. -/
abbrev Lists (ι Q : Type*) := (i : ι) → ({j : ι // j ≠ i} → Q) → Finset Q

/-- Peel a short line at each step and only write its list once. -/
theorem cover [Fintype ι] (F : Finset (ι → Q)) {l : ℝ} (hl : 0 ≤ l)
    (hsmall : (F.card : ℝ) < l ^ Fintype.card ι) :
    ∃ L : Lists ι Q, (∀ i a, ((L i a).card : ℝ) ≤ l) ∧
      ∀ x ∈ F, ∃ i, x i ∈ L i (dropAt i x) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · have hthin : ∃ x ∈ F, ∃ i, ((line F i (dropAt i x)).card : ℝ) ≤ l := by
        by_contra! h
        apply hsmall.not_ge
        rw [← card_univ]
        exact power_le_card univ F hn hl (fun x hx i _ => (h x hx i).le)
      obtain ⟨x, hx, i, hi⟩ := hthin
      let R := F.filter (fun y => dropAt i y ≠ dropAt i x)
      have hR : R ⊂ F := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        exact (mem_filter.mp (h hx)).2 rfl
      obtain ⟨L, hL, hcover⟩ := ih R hR
        (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hR.1)) hsmall)
      let update (j : ι) (a : {k : ι // k ≠ j} → Q) : Finset Q :=
        if j = i ∧ a = dropAt j x then line F i (dropAt i x) else L j a
      refine ⟨update, ?_, ?_⟩
      · intro j a
        unfold update
        split
        · exact hi
        · exact hL j a
      · intro y hy
        by_cases he : dropAt i y = dropAt i x
        · refine ⟨i, ?_⟩
          unfold update
          rw [ite_eq_left ⟨rfl, he⟩]
          exact mem_line.mpr ⟨y, hy, he, rfl⟩
        · obtain ⟨j, hj⟩ := hcover y (mem_filter.mpr ⟨hy, he⟩)
          refine ⟨j, ?_⟩
          unfold update
          rw [ite_eq_right]
          · exact hj
          · rintro ⟨rfl, h⟩
            exact he h
    · refine ⟨fun _ _ => ∅, fun _ _ => ?_, fun x hx => (hn ⟨x, hx⟩).elim⟩
      simpa only [card_empty, Nat.cast_zero] using hl

/-- Every correct prediction, with ancillary data d and a
projection value p, gives at least one list hit. No list takes p as input. -/
theorem prediction_lists [Fintype ι] {D P : Type*} (A : Finset P)
    (predict : D → P → ι → Q) {l : ℝ} (hl : 0 ≤ l)
    (hA : (A.card : ℝ) < l ^ Fintype.card ι) :
    ∃ L : D → Lists ι Q, (∀ d i a, ((L d i a).card : ℝ) ≤ l) ∧
      ∀ (d : D) (p : P), p ∈ A → ∀ x : ι → Q, x = predict d p →
        ∃ i, x i ∈ L d i (dropAt i x) := by
  classical
  have h (d : D) := cover (A.image (predict d)) hl
    (lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) hA)
  choose L hL hhit using h
  refine ⟨L, hL, ?_⟩
  rintro d p hp _ rfl
  exact hhit d _ (mem_image_of_mem _ hp)

/-- Apply the covering theorem to every representative function in a family.
The representatives may be selected after the vertex set is fixed. -/
theorem representative_lists {T V : Type*} {K D P : T → Type*} [∀ t, Fintype (K t)]
    (I : Finset T) (good : Finset V) (data : ∀ t, V → D t) (proj : ∀ t, V → P t)
    (value : ∀ t, V → K t → Q) (rep : ∀ t, D t × P t → V) (A : ∀ t, Finset (P t))
    {l : ℝ} (hl : 0 ≤ l) (hA : ∀ t ∈ I, ((A t).card : ℝ) < l ^ Fintype.card (K t))
    (hp : ∀ x ∈ good, ∀ t ∈ I, proj t x ∈ A t)
    (hrep : ∀ x ∈ good, ∀ t ∈ I, value t x = value t (rep t (data t x, proj t x))) :
    ∃ L : ∀ t, D t → Lists (K t) Q,
      (∀ t ∈ I, ∀ d i a, ((L t d i a).card : ℝ) ≤ l) ∧
      ∀ x ∈ good, ∀ t ∈ I, ∃ i, value t x i ∈ L t (data t x) i (dropAt i (value t x)) := by
  classical
  have h (t : T) (ht : t ∈ I) :=
    prediction_lists (A t) (fun d p => value t (rep t (d, p))) hl (hA t ht)
  choose L hL hhit using h
  refine ⟨fun t => if ht : t ∈ I then L t ht else fun _ _ _ => ∅, ?_, ?_⟩
  · intro t ht
    simp only [dite_eq_left ht]
    exact hL t ht
  · intro x hx t ht
    simp only [dite_eq_left ht]
    exact hhit t ht _ _ (hp x hx t ht) _ (hrep x hx t ht)

end LongHoles.Fibres
