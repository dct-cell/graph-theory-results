module

public import Six.PrismTreeFacts

/-! Bridge from labelled word graphs to the hypotheses for the four-cycle proof. -/

namespace Six.Tree
open Finset SimpleGraph

variable {Ω V α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R : ℕ} (T : Tree Ω d R) {h : ℕ} {dec : Decoder Ω}
  {x y z w : Ω → α} {u v : Finset Ω}

/-- If the third word copies the second endpoint on a row where the
two endpoints disagree, the reverse inclusion of first-level agreements
is impossible. -/
public theorem firstFromRow {j : ℕ} (h₁ : 1 ≤ j) (hj : j ≤ R)
    (hv : v ∈ T.rows x z) (hne : v ∉ T.rows y z)
    (hc : T.agreeAt j x y ⊆ T.agreeAt j x z ∨ T.agreeAt j x z ⊆ T.agreeAt j x y) :
    T.agreeAt 1 x y ⊆ T.agreeAt 1 x z := by
  rcases hc with hc | hc
  · exact T.agreeAt_mono h₁ hj hc
  · exact (hne (T.agreeAt_trans (T.agreeAt_mono (Nat.zero_le _) hj hc hv) hv)).elim

/-- The children of a shared row have the same status on the two opposite
edges. Each inclusion is transported from its own stopping depth to level one. -/
public theorem oppositeRows
    (hxy : T.Valid h dec (T.rows x y) (T.micro h x y))
    (hzw : T.Valid h dec (T.rows z w) (T.micro h z w))
    (hu : u ∈ T.rows y z) (hux : u ∉ T.rows x y) (huz : u ∉ T.rows z w)
    (hxz : T.agreeAt 1 x z ⊆ T.agreeAt 1 x w)
    (hwy : T.agreeAt 1 w y ⊆ T.agreeAt 1 w x) :
    T.rows x y = T.rows z w := by
  obtain ⟨hu₀,he⟩ := T.mem_agreeAt.mp hu
  have h₁ := hxy.legal.2.1
  have h₂ := hzw.legal.2.1
  have h₁' : ¬u ⊆ cover (T.micro h x y) :=
    fun hsub => hux (hxy.rows ▸ (mem_filter.mpr ⟨hu₀,hsub⟩ :
      u ∈ kids (T.layer 0) (cover (T.micro h x y))))
  have h₂' : ¬u ⊆ cover (T.micro h z w) :=
    fun hsub => huz (hzw.rows ▸ (mem_filter.mpr ⟨hu₀,hsub⟩ :
      u ∈ kids (T.layer 0) (cover (T.micro h z w))))
  refine (hxy.reads 0 h₁ u hu₀ h₁').symm.trans (Eq.trans ?_ (hzw.reads 0 h₂ u hu₀ h₂'))
  apply congrArg (dec 0 u)
  ext c
  simp only [kids, mem_filter]
  apply and_congr_right
  rintro ⟨hc,hcu⟩
  unfold micro
  rw [T.subset_cover_agree_iff h₁ hxy.legal.2.2.1 hc,
    T.subset_cover_agree_iff h₂ hzw.legal.2.2.1 hc]
  constructor
  · intro h
    have h₃ (a) (ha : a ∈ c) := (h a ha).trans (he a (hcu ha))
    have hw := (T.mem_agreeAt.mp (hxz (T.mem_agreeAt.mpr ⟨hc,h₃⟩))).2
    exact fun a ha => (h₃ a ha).symm.trans (hw a ha)
  · intro h
    have h₃ (a) (ha : a ∈ c) := ((he a (hcu ha)).trans (h a ha)).symm
    have hw := (T.mem_agreeAt.mp (hwy (T.mem_agreeAt.mpr ⟨hc,h₃⟩))).2
    exact fun a ha => (hw a ha).symm.trans (h₃ a ha)

/-- Only actual decoding and no-mixing at the stopping level are needed. -/
public theorem prismGeometry (h : ℕ) (word : V → Ω → α)
    (G : SimpleGraph V) (dec : Decoder Ω)
    (hv : ∀ {x y}, G.Adj x y →
      T.Valid h dec ((T.tags h word).P x y) ((T.tags h word).T x y))
    (hc : ∀ {x y}, G.Adj x y → ∀ z : V,
      let j := heightOf h ((T.tags h word).P x y)
      T.agreeAt j (word z) (word x) ⊆ T.agreeAt j (word z) (word y) ∨
      T.agreeAt j (word z) (word y) ⊆ T.agreeAt j (word z) (word x)) :
    PrismGeometry G (T.tags h word) where
  symm := T.tags_symm h word
  trans := fun ha hb => T.agreeAt_trans ha hb
  compare := by
    intro x y z hyz
    have hR := (hv hyz).legal.2.2.1
    exact (hc hyz x).imp (T.agreeAt_mono (Nat.zero_le _) hR)
      (T.agreeAt_mono (Nat.zero_le _) hR)
  triangleLeaves := by
    intro x y z _ _ hyz he hp
    exact T.baseCover hp.1 (hv hyz).legal.2.2.1 (le_of_eq (congrArg Prod.snd he))
  commonRow := by
    intro x y z hxy hxz hne
    have he := T.sharedNode (i := 0) (x := word x) (y := word y) (z := word z) (h := h)
      (hv hxy).legal.2.2.1 (hv hxz).legal.2.2.1
      (Nat.zero_le _) (Nat.zero_le _) hne (hc hxy z) (hc hxz y)
    exact Prod.ext he.1 (congrArg cover he.2)
  commonNode := by
    intro x y z w hxy hxz _ _ he h₁ h₂ hne
    have hmiss := T.commonMicroMiss (w := word w) (x := word x) (y := word y) (z := word z)
      (h := h) (le_of_eq (congrArg Prod.snd he)) hne h₁ (hv hxy).legal.2.2.1
    have hrow := T.sharedNode (x := word x) (y := word y) (z := word z) (h := h)
      (hv hxy).legal.2.2.1 (hv hxz).legal.2.2.1 (heightOf_mono h₁) (heightOf_mono h₂)
      hmiss (hc hxy z) (hc hxz y)
    exact Prod.ext hrow.1 (congrArg cover hrow.2)
  opposite := by
    intro x y z w s ha hb
    obtain ⟨u,hu,hux,huz⟩ := ha
    obtain ⟨v,hv',hvx,hvz⟩ := hb
    have hxw : v ∈ T.rows (word x) (word w) := by rw [T.rows_symm]; exact hv'
    have hvy : v ∉ T.rows (word y) (word x) := by rw [T.rows_symm]; exact hvx
    exact T.oppositeRows (hv s.xy) (hv s.zw) hu hux huz
      (T.firstFromRow (hv s.zw).legal.2.1 (hv s.zw).legal.2.2.1 hxw hvz (hc s.zw x))
      (T.firstFromRow (hv s.xy.symm).legal.2.1 (hv s.xy.symm).legal.2.2.1 hv' hvy
        (hc s.xy.symm w))

end Six.Tree
