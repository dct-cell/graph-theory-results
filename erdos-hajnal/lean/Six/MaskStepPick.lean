module

public import Six.MaskStepSelect
public import Six.Fill
public import Mathlib.Data.Fintype.Powerset

/-! Choosing the common family of child blocks by a finite second moment bound. -/

@[expose] public section
open Finset
noncomputable section
namespace Six
namespace MaskStep

variable {Ω : Type} [DecidableEq Ω]

/-- A child leaves enough of its own coordinates outside the mask. -/
def ready (C : Finset (Finset Ω)) (n w : ℕ) (Z : Finset Ω) :=
  C.filter fun v => (w : ℝ) / (2 * (n:ℝ)^2) ≤ ((v \ Z).card : ℝ)

/-- The test at a child conditions on the sample with that very child erased. -/
def blocked (f : Rank Ω) (C : Finset (Finset Ω)) (n w : ℕ)
    (Z : Finset Ω) (Y : Finset (Finset Ω)) :=
  (ready C n w Z).filter fun v =>
    f.cond v (Z ∪ (Y.erase v).biUnion id) < (w:ℝ)/(4 * (n:ℝ)^4)

lemma cond_biUnion (f : Rank Ω) (S : Finset (Finset Ω)) (Z : Finset Ω) :
    f.cond (S.biUnion id) Z ≤ ∑ u ∈ S, f.cond u Z := by
  induction S using Finset.induction_on with
  | empty => simp [Rank.cond]
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (f.cond_subadd a _ _).trans (add_le_add le_rfl ih)

variable [Fintype Ω] {P C : Finset (Finset Ω)} {w n n' : ℕ}

lemma sample_card (lc : Layer C n' w) (Y : Finset (Finset Ω)) (hY : Y ⊆ C) :
    (Y.biUnion id).card = Y.card * w := by
  have hp : (Y : Set (Finset Ω)).PairwiseDisjoint id :=
    fun u hu v hv h => lc.disj u (hY hu) v (hY hv) h
  rw [card_biUnion hp]
  calc
    _ = ∑ _u ∈ Y, w := sum_congr rfl fun u h => lc.width u (hY h)
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma sample_free (lc : Layer C n' w) (Y : Finset (Finset Ω)) (hY : Y ⊆ C)
    (Z : Finset Ω) :
    (((Y.biUnion id) \ Z).card : ℝ) = ∑ u ∈ Y, ((u \ Z).card : ℝ) := by
  have hp : (Y : Set (Finset Ω)).PairwiseDisjoint (fun u => u \ Z) :=
    fun u hu v hv h => Disjoint.mono sdiff_subset sdiff_subset (lc.disj u (hY hu) v (hY hv) h)
  have he : Y.biUnion id \ Z = Y.biUnion (fun u => u \ Z) := by
    ext x
    simp only [mem_sdiff, mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨v,hv,hx⟩, hz⟩
      exact ⟨v,hv,hx,hz⟩
    · rintro ⟨v,hv,hx,hz⟩
      exact ⟨⟨v,hv,hx⟩, hz⟩
  rw [he, card_biUnion hp, Nat.cast_sum]

lemma ready_many {f : Rank Ω} {Z u : Finset Ω}
    (hn : 100 ≤ n) (lc : Layer C (n^20) w) (sp : Splits P C (n^19))
    (hg : Good f P (1 / (n:ℝ)^2) Z) (hu : u ∈ P) (huz : ¬u ⊆ Z) :
    (n:ℝ)^17 / 2 ≤ (kids C u ∩ ready C n w Z).card := by
  let A := kids C u
  let U := ready C n w Z
  have hA : A ⊆ C := filter_subset _ _
  have hp : A.biUnion id = u := sp.part u hu
  have hcar : A.card = n^19 := sp.count u hu
  have hw : (0:ℝ) < w := by exact_mod_cast lc.pos
  have hnp : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hnp
  have hwidth : u.card = n^19 * w := by
    have hw' := sample_card lc A hA
    rwa [hp, hcar] at hw'
  have hsum : (∑ v ∈ A, ((v \ Z).card : ℝ)) ≤
      (A.card : ℝ) * ((w:ℝ) / (2 * (n:ℝ)^2)) + (A ∩ U).card * (w:ℝ) := by
    calc
      _ ≤ ∑ v ∈ A, ((w:ℝ) / (2 * (n:ℝ)^2) + if v ∈ U then (w:ℝ) else 0) := by
        refine sum_le_sum fun v hv => ?_
        by_cases h : v ∈ U
        · rw [ite_eq_left h]
          have hle : (v \ Z).card ≤ w :=
            (card_le_card sdiff_subset).trans_eq (lc.width v (hA hv))
          exact le_trans (by exact_mod_cast hle) (le_add_of_nonneg_left (by positivity))
        · rw [ite_eq_right h, add_zero]
          exact le_of_not_ge (fun ht => h (mem_filter.mpr ⟨hA hv,ht⟩))
      _ = _ := by
        have he : A.filter (· ∈ U) = A ∩ U := by ext; simp
        rw [sum_add_distrib, sum_const, ← sum_filter, he, sum_const]
        simp only [nsmul_eq_mul]
  have hg' := hg.gap u hu huz
  have hcon : 1 / (n:ℝ)^2 * ((n:ℝ)^19 * w) ≤
      (n:ℝ)^19 * ((w:ℝ) / (2 * (n:ℝ)^2)) + ((A ∩ U).card : ℝ) * w := by
    rw [hwidth, Nat.cast_mul, Nat.cast_pow] at hg'
    rw [← sample_free lc A hA, hp, hcar, Nat.cast_pow] at hsum
    exact hg'.trans hsum
  change (n:ℝ)^17 / 2 ≤ ((A ∩ U).card : ℝ)
  field_simp at hcon
  linarith


lemma blocked_card (f : Rank Ω) (hn : 100 ≤ n) (lc : Layer C (n^20) w)
    {Z : Finset Ω} (hg : Good f P (1 / (n:ℝ)^2) Z)
    (Y : Finset (Finset Ω)) (hY : Y ⊆ C) :
    ((blocked f C n w Z Y \ Y).card : ℝ) ≤ 4*(n:ℝ)^4*Y.card := by
  let T := blocked f C n w Z Y \ Y
  let V := Y.biUnion id
  let U := T.biUnion id
  have hT : T ⊆ C := by
    intro v hv
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).1
  have hw : (0:ℝ) < w := by exact_mod_cast lc.pos
  have hnp : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hnp
  have hlow : (T.card:ℝ) * ((w:ℝ)/(2*(n:ℝ)^4)) ≤ f.cond U Z := by
    have h1 : (T.card:ℝ)*((w:ℝ)/(2*(n:ℝ)^2)) ≤ ((U \ Z).card : ℝ) := by
      change _ ≤ ((T.biUnion id \ Z).card : ℝ)
      rw [sample_free lc T hT]
      calc
        _ = ∑ _i ∈ T, ((w:ℝ)/(2*(n:ℝ)^2)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun v hv =>
          (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2
    calc
      _ = 1/(n:ℝ)^2 * ((T.card:ℝ)*((w:ℝ)/(2*(n:ℝ)^2))) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hg.lower U)
  have hupper : f.cond U (Z ∪ V) ≤ (T.card:ℝ)*((w:ℝ)/(4*(n:ℝ)^4)) := by
    calc
      _ ≤ ∑ v ∈ T, f.cond v (Z ∪ V) := cond_biUnion f T _
      _ ≤ ∑ _v ∈ T, ((w:ℝ)/(4*(n:ℝ)^4)) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hb, hnY⟩ := mem_sdiff.mp hv
        have hb' := (mem_filter.mp hb).2
        rw [erase_eq_of_notMem hnY] at hb'
        exact le_of_lt hb'
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcard : f.cond V Z ≤ (Y.card:ℝ)*w := by
    rw [← Nat.cast_mul, ← sample_card lc Y hY]
    exact f.cond_le_card _ _
  have ht : f.cond U Z ≤ f.cond V Z + f.cond U (Z ∪ V) := by
    rw [← f.chain]
    exact f.cond_mono subset_union_right _
  have h : (T.card:ℝ)*((w:ℝ)/(2*(n:ℝ)^4)) ≤
      (Y.card:ℝ)*w + (T.card:ℝ)*((w:ℝ)/(4*(n:ℝ)^4)) :=
    hlow.trans (ht.trans (add_le_add hcard hupper))
  change (T.card:ℝ) ≤ 4*(n:ℝ)^4*Y.card
  field_simp at h
  linarith

end MaskStep

open MaskStep

/-- Common child blocks with enough individually removable control slots at every
active parent and every mask. -/
theorem pickSlots {Ω : Type} [DecidableEq Ω] [Fintype Ω] (f : Rank Ω)
    {P C masks : Finset (Finset Ω)} {n w W c : ℕ}
    (hn : 100 ≤ n) (hc : 8*c ≤ n^5) (lp : Layer P n W)
    (lc : Layer C (n^20) w) (sp : Splits P C (n^19))
    (hm : masks.card ≤ n^2) (hg : ∀ Z ∈ masks, Good f P (1/(n:ℝ)^2) Z) :
    ∃ Y : Finset (Finset Ω), Y ⊆ C ∧ Y.card ≤ 2*n^8 ∧
      ∀ Z ∈ masks, ∀ u ∈ P, ¬u ⊆ Z →
      ∃ K : Finset (Finset Ω), K ⊆ kids C u ∩ Y ∧ K.card = c ∧
        ∀ v ∈ K, (w:ℝ)/(4*(n:ℝ)^4) ≤ f.cond v (Z ∪ (Y.biUnion id \ v)) := by
  let A (Z u : Finset Ω) := kids C u ∩ ready C n w Z
  let B := blocked f C n w
  have ha : ∀ Z ∈ masks, ∀ u ∈ P, A Z u ⊆ C :=
    fun _ _ _ _ => inter_subset_left.trans (filter_subset _ _)
  have hb : ∀ Z ∈ masks, ∀ Y ⊆ C, B Z Y ⊆ C :=
    fun _ _ _ _ => (filter_subset _ _).trans (filter_subset _ _)
  have hfree : ∀ Z ∈ masks, ∀ i ∈ C, ∀ T ⊆ C, ∀ U ⊆ C, T.erase i = U.erase i →
      (i ∈ B Z T ↔ i ∈ B Z U) := by
    intro Z _ i _ T _ U _ he
    simp only [B, blocked, mem_filter, he]
  obtain ⟨Y,hY,hYc,hall⟩ := choose_sample C P masks A B hn lc.count lp.count hm ha hb
    hfree (fun Z hz => blocked_card f hn lc (hg Z hz))
  refine ⟨Y, hY, hYc, ?_⟩
  intro Z hZ u hu huz
  let E := (A Z u ∩ Y) \ B Z Y
  have he : (n:ℝ)^5/8 ≤ E.card :=
    hall Z hZ u hu (ready_many hn lc sp (hg Z hZ) hu huz)
  have hc' : c ≤ E.card := by
    have hn' : 8*(c:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast hc
    have hf : (c:ℝ) ≤ E.card := by linarith
    exact_mod_cast hf
  obtain ⟨K,hK,hcK⟩ := exists_subset_card_eq hc'
  refine ⟨K, ?_, hcK, ?_⟩
  · intro v hv
    obtain ⟨h, _⟩ := mem_sdiff.mp (hK hv)
    obtain ⟨hA,hvY⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_inter.mp hA).1,hvY⟩
  · intro v hv
    obtain ⟨h, hnb⟩ := mem_sdiff.mp (hK hv)
    have ha' : v ∈ ready C n w Z := (mem_inter.mp (mem_inter.mp h).1).2
    have hgo : (w:ℝ)/(4*(n:ℝ)^4) ≤ f.cond v (Z ∪ (Y.erase v).biUnion id) :=
      le_of_not_gt fun hf => hnb (mem_filter.mpr ⟨ha',hf⟩)
    refine hgo.trans (f.cond_anti (union_subset_union (Subset.refl Z) ?_) _)
    intro i hi
    obtain ⟨hi',hiv⟩ := mem_sdiff.mp hi
    obtain ⟨v', hv', hv'i⟩ := mem_biUnion.mp hi'
    have hne : v' ≠ v := by
      intro h
      subst v'
      exact hiv hv'i
    exact mem_biUnion.mpr ⟨v', mem_erase.mpr ⟨hne,hv'⟩, hv'i⟩

end Six

