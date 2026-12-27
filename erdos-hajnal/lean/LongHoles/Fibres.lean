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

open scoped Classical
variable {V α : Type*} {f : Set ι → ι → α → Q} {B M l sMax s : ℕ}
  {word : V → ι → α} {W₀ good : Finset V}
  {I : Finset (Set ι)} {blocks : Finset (Finset ι)} {R : Finset ι}
  {cand : Finset ι → Finset (Set ι)}

/-- The exact numerical data to which the uniform list bound applies. -/
def key (f : Set ι → ι → α → Q) (S : Set ι) (j : ι) (u : ι → α) :=
  ((fun T : {T : Set ι // T ⊂ S} => fun i : {i : ι // i ∉ T.val} => f T i (u i)),
   (fun i : {i : ι // i ∉ S ∧ i ≠ j} => f S i (u i)))

theorem key_eq {S : Set ι} {j : ι} {u v : ι → α} :
    key f S j u = key f S j v ↔
    (∀ T ⊂ S, ∀ i ∉ T, f T i (u i) = f T i (v i)) ∧
    (∀ i ∉ S, i ≠ j → f S i (u i) = f S i (v i)) := by
  constructor
  · intro h
    exact ⟨fun T hT i hi => congrFun (congrFun (congrArg Prod.fst h) ⟨T, hT⟩) ⟨i, hi⟩,
      fun i hi hij => congrFun (congrArg Prod.snd h) ⟨i, hi, hij⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (funext fun T => funext fun i => h₁ T T.property i i.property)
      (funext fun i => h₂ i i.property.1 i.property.2)

/-- Extend lists defined on a restricted set of vertices to numerical keys.
Unrepresented keys receive the empty list. -/
noncomputable def byKey {Z : Type*} (valid : V → Prop) (k : V → Z)
    (g : V → Finset Q) (z : Z) :=
  if h : ∃ v, valid v ∧ k v = z then g h.choose else ∅

theorem byKey_card {Z : Type*} (valid : V → Prop) (k : V → Z)
    (g : V → Finset Q) (h : ∀ v, valid v → #(g v) ≤ l) (z : Z) :
    #(byKey valid k g z) ≤ l := by
  unfold byKey
  split
  next hex => exact h _ hex.choose_spec.1
  next => simp

theorem byKey_spec {Z : Type*} (valid : V → Prop) (k : V → Z)
    (g : V → Finset Q) (v : V) (hv : valid v)
    (hc : ∀ w, valid w → k w = k v → g w = g v) :
    byKey valid k g (k v) = g v := by
  have hex : ∃ w, valid w ∧ k w = k v := ⟨v, hv, rfl⟩
  rw [byKey, dite_eq_left hex]
  exact hc _ hex.choose_spec.1 hex.choose_spec.2

/-- Simultaneous short lists of possible letters of correctly predicted words. -/
theorem letters_of_representatives [Fintype ι] [DecidableEq ι]
    {D P : Set ι → Type*} [∀ S, DecidableEq (P S)]
    (data : ∀ S, V → D S) (proj : ∀ S, V → P S)
    (rep : ∀ S, D S × P S → V)
    (hu : LongHoles.Lists.WordUniform B M l sMax f)
    (hgood : good ⊆ W₀)
    (hs : s ≤ sMax) (hsize : ∀ S ∈ I, S.ncard = s)
    (hsub : ∀ A ∈ blocks, cand A ⊆ I) (hn : ∀ A ∈ blocks, #R * M < #(cand A))
    (hR : ∀ S ∈ I, ∀ j ∉ S, j ∈ R)
    (hdata : ∀ A ∈ blocks, ∀ S ∈ cand A, ∀ x ∈ W₀, ∀ y ∈ W₀,
      (∀ i ∈ A, i ∈ S → word x i = word y i) →
      (∀ T ⊂ S, ∀ i ∉ T, f T i (word x i) = f T i (word y i)) →
      data S x = data S y)
    (hproj : ∀ S ∈ I, #(W₀.image (proj S)) < l ^ Fintype.card {j : ι // j ∉ S})
    (hrep : ∀ x ∈ good, ∀ S ∈ I,
      (fun j : {j : ι // j ∉ S} => f S j (word x j)) =
      (fun j : {j : ι // j ∉ S} => f S j (word (rep S (data S x, proj S x)) j))) :
    ∃ H : ∀ A : Finset ι, ∀ j : ι, (↥(A.erase j) → α) → Finset α,
      (∀ A j z, #(H A j z) < B) ∧
      ∀ x ∈ good, ∀ A ∈ blocks, ∃ j ∈ R, word x j ∈ H A j (fun i => word x i.val) := by
  let value (S : Set ι) (x : V) (j : {j : ι // j ∉ S}) := f S j (word x j)
  obtain ⟨L, hlen, hhit⟩ := representative_lists I good data proj value rep
    (fun S => W₀.image (proj S)) (Nat.cast_nonneg (α := ℝ) l)
    (fun S hS => by exact_mod_cast hproj S hS)
    (fun _ hx _ _ => mem_image_of_mem _ (hgood hx)) hrep
  let g (j : ι) (S : Set ι) (x : V) :=
    if hj : j ∉ S then L S (data S x) ⟨j, hj⟩ (dropAt ⟨j, hj⟩ (value S x)) else ∅
  have hits : ∀ x ∈ good, ∀ S ∈ I, ∃ j ∈ R, j ∉ S ∧ f S j (word x j) ∈ g j S x := by
    intro x hx S hS
    obtain ⟨j, hj⟩ := hhit x hx S hS
    refine ⟨j, hR _ hS _ j.property, j.property, ?_⟩
    unfold g
    rw [dite_eq_left j.property]
    exact hj
  let valid (A : Finset ι) (j : ι) (z : ↥(A.erase j) → α) (S : Set ι) (x : V) :=
    A ∈ blocks ∧ S ∈ cand A ∧ j ∉ S ∧ x ∈ W₀ ∧
    ∀ i : ↥(A.erase j), word x i.val = z i
  let raw (A : Finset ι) (j : ι) (z : ↥(A.erase j) → α) (S : Set ι) (u : ι → α) :=
    byKey (valid A j z S) (fun x => key f S j (word x)) (g j S) (key f S j u)
  have hraw (A : Finset ι) (j : ι) (z : ↥(A.erase j) → α) (S : Set ι) (u : ι → α) :
      #(raw A j z S u) ≤ l := by
    refine byKey_card _ _ _ ?_ _
    intro x hx
    obtain ⟨hA, hS, hj, _, _⟩ := hx
    unfold g
    rw [dite_eq_left hj]
    exact_mod_cast hlen S (hsub A hA hS) (data S x) ⟨j, hj⟩ (dropAt ⟨j, hj⟩ (value S x))
  have results (A : Finset ι) (j : ι) (z : ↥(A.erase j) → α) :=
    hu s hs j (raw A j z) (hraw A j z) (by
      intro S _ _ u v h₁ h₂
      unfold raw
      rw [key_eq.mpr ⟨h₁, h₂⟩])
  choose H hB hH using results
  refine ⟨H, hB, ?_⟩
  intro x hx A hA
  obtain ⟨j, hj, t, ht, htM, ht'⟩ :=
    Collision.block_hits cand (fun x S j => j ∉ S ∧ f S j (word x j) ∈ g j S x)
      hsub hn hits x hx A hA
  refine ⟨j, hj, hH A j (fun i => word x i.val) (word x) t htM ?_⟩
  intro S hS
  obtain ⟨hjS, hF⟩ := ht' S hS
  refine ⟨hsize S (hsub A hA (ht hS)), hjS, ?_⟩
  unfold raw
  suffices h : byKey (valid A j (fun i => word x i.val) S)
      (fun y => key f S j (word y)) (g j S) (key f S j (word x)) = g j S x by
    rw [h]
    exact hF
  apply byKey_spec _ _ _ x ⟨hA, ht hS, hjS, hgood hx, fun _ => rfl⟩
  intro y hy e
  obtain ⟨_, _, _, hy₀, hz⟩ := hy
  obtain ⟨he₁, he₂⟩ := key_eq.mp e
  have heq : data S y = data S x := by
    refine hdata A hA S (ht hS) y hy₀ x (hgood hx) ?_ he₁
    intro i hi hiS
    have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    exact hz ⟨i, mem_erase.mpr ⟨hij, hi⟩⟩
  have hd : dropAt ⟨j, hjS⟩ (value S y) = dropAt ⟨j, hjS⟩ (value S x) := by
    funext i
    exact he₂ i.val i.val.property (fun h => i.property (Subtype.ext h))
  unfold g
  rw [dite_eq_left hjS, dite_eq_left hjS, heq, hd]

end LongHoles.Fibres
