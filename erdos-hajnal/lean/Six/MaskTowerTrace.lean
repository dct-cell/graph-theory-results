module

public import Six.MaskTowerDefs
public import Six.TreeBasic

/-! Keeping the full-subtree tests at one depth keeps all coarser tests. -/

@[expose] public section
open Finset
namespace Six.MaskTower

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {d R h t j : ℕ} {T : Tree Ω d R}
    {X Y : Node Ω} {P : Pattern Ω} {dec : Decoder Ω}

/-- A node is entirely present iff every immediate child is present. -/
theorem children {u : Node Ω} (hj : j < R) (hu : u ∈ T.layer j) (X : Node Ω) :
    u ⊆ X ↔ ∀ v ∈ kids (T.layer (j+1)) u, v ⊆ X := by
  constructor
  · exact fun hu' _ hv => (mem_filter.mp hv).2.trans hu'
  · intro ha i hi
    rw [← (T.splits j hj).part u hu] at hi
    obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp hi
    exact ha v hv hiv

theorem down (ht : t ≤ R) (same : ∀ u ∈ T.layer t, u ⊆ X ↔ u ⊆ Y)
    (hj : j ≤ t) (u : Node Ω) (hu : u ∈ T.layer j) : u ⊆ X ↔ u ⊆ Y := by
  induction hj with
  | refl => exact same u hu
  | @step t _ ih =>
    apply ih (by omega)
    intro a ha
    rw [children (T := T) (j := t) ht ha, children (T := T) (j := t) ht ha]
    exact forall_congr' fun v => forall_congr' fun hv =>
      same v (mem_filter.mp hv).1

theorem rows_same (ht : t ≤ R) (same : ∀ u ∈ T.layer t, u ⊆ X ↔ u ⊆ Y) :
    kids (T.layer 0) X = kids (T.layer 0) Y :=
  filter_congr (down ht same (Nat.zero_le t))

theorem reads_of_same (ht : t ≤ R) (same : ∀ u ∈ T.layer t, u ⊆ X ↔ u ⊆ Y)
    (hr : T.Reads dec P t Y) : T.Reads dec P t X := by
  intro l hl u hu hnu
  have hkid : kids (kids (T.layer (l+1)) u) X = kids (kids (T.layer (l+1)) u) Y :=
    filter_congr fun v hv => down ht same hl v (mem_filter.mp hv).1
  rw [hkid]
  exact hr l hl u hu (fun hy => hnu ((down ht same hl.le u hu).mpr hy))

theorem reads_next (ht : t < R) (same : ∀ u ∈ T.layer t, u ⊆ X ↔ u ⊆ Y)
    (hr : T.Reads dec P t Y)
    (hs : ∀ u ∈ T.layer t, ¬ u ⊆ Y →
      dec t u (kids (kids (T.layer (t+1)) u) X) = P) :
    T.Reads dec P (t+1) X := by
  intro l hl u hu hnu
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt|rfl
  · exact reads_of_same ht.le same hr l hlt u hu hnu
  · exact hs u hu (fun hy => hnu ((same u hu).mpr hy))

theorem cover_kids_subset (T : Tree Ω d R) (t : ℕ) (X : Node Ω) :
    cover (kids (T.layer t) X) ⊆ X := by
  intro i hi
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hv).2 hiv

/-- Read the micro-label from the final intersection. The marker is the
additional position consisting of the whole leaf set. -/
theorem finalize {initial A final : Pattern Ω}
    (ht : t ≤ R) (hp : T.Legal h P) (he : heightOf h P = t)
    (hne : P ≠ T.layer 0) (hs : A ⊆ final)
    (hrow : kids (T.layer 0) (maskInter A) = P)
    (hr : T.Reads dec P t (maskInter A))
    (hb : (maskInter A \ maskInter initial).card ≤ wt d R 0) :
    ∃ L, T.Valid h dec P L ∧ (cover L \ maskInter initial).card ≤ wt d R 0 ∧
      ∀ v ∈ T.pos h P \ L, ∃ Z ∈ final, cover L ⊆ Z ∧ ¬ v ⊆ Z := by
  let L := kids (T.layer t) (maskInter A)
  have hL : cover L ⊆ maskInter A := cover_kids_subset T t _
  have same (u : Node Ω) (hu : u ∈ T.layer t) :
      u ⊆ cover L ↔ u ⊆ maskInter A :=
    ⟨fun h => h.trans hL,fun h => subset_cover_of_mem (mem_filter.mpr ⟨hu,h⟩)⟩
  have valid : T.Valid h dec P L := by
    refine ⟨hp,?_,(rows_same ht same).trans hrow,?_⟩
    · rw [he]
      exact filter_subset _ _
    · rw [he]
      exact reads_of_same ht same hr
  refine ⟨L,valid,(card_le_card (sdiff_subset_sdiff hL (Subset.refl _))).trans hb,?_⟩
  intro v hv
  obtain ⟨hv,hout⟩ := mem_sdiff.mp hv
  have hmiss : ¬ v ⊆ maskInter A := by
    intro hsub
    unfold Tree.pos at hv
    rw [he] at hv
    rcases mem_insert.mp hv with rfl|hv
    · apply hne
      rw [← hrow]
      exact filter_true_of_mem fun u _ => (subset_univ u).trans hsub
    · exact hout (mem_filter.mpr ⟨hv,hsub⟩)
  rw [subset_maskInter] at hmiss
  push Not at hmiss
  obtain ⟨Z,hZ,hnZ⟩ := hmiss
  exact ⟨Z,hs hZ,hL.trans (maskInter_subset hZ),hnZ⟩

end Six.MaskTower
