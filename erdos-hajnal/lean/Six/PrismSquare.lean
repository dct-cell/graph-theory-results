module

public import Six.PrismTriangle

namespace Six
open SimpleGraph Finset

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
variable {x y z w : V}

namespace PrismSquare

public theorem rot (s : PrismSquare G x y z w) : PrismSquare G y z w x :=
  ⟨s.yz, s.zw, s.wx, s.xy, s.yw, fun h => s.xz h.symm, s.neYW, s.neXZ.symm⟩

public theorem rev (s : PrismSquare G x y z w) : PrismSquare G x w z y :=
  ⟨s.wx.symm, s.zw.symm, s.yz.symm, s.xy.symm, s.xz,
    fun h => s.yw h.symm, s.neXZ, s.neYW.symm⟩

end PrismSquare

namespace PrismLabels

public theorem corners_unrot (h : D.corners y z w x) : D.corners x y z w := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁.symm,h₂.symm⟩
  · exact Or.inl ⟨h₂,h₁⟩

public theorem corners_rev (h : D.corners x w z y) : D.corners x y z w := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₂,h₁⟩

end PrismLabels

namespace SquareProof

private theorem oppSubset (g : PrismGeometry G D) (s : PrismSquare G x y z w)
    (h : D.tag x y = D.tag x w) (hn : D.tag z y ≠ D.tag z w) :
    D.P x y ⊆ D.P z y := by
  have ha : D.P y w ⊆ D.P z y := by
    by_contra hh
    exact hn (g.commonRow s.yz.symm s.zw hh)
  exact Finset.Subset.trans (g.through (le_of_eq (PrismLabels.P_eq h))) ha

private theorem oppEqual (g : PrismGeometry G D) (f : PrismFilter G D)
    (s : PrismSquare G x y z w)
    (h : D.tag x y = D.tag x w) (hn : D.tag z y ≠ D.tag z w) :
    D.P x y = D.P z y := by
  have hy := oppSubset g s h hn
  have hw := oppSubset g s.rev h.symm (Ne.symm hn)
  rw [← PrismLabels.P_eq h] at hw
  have hm : D.fullMicro x y ⊆ D.fullMicro z y := by
    by_contra hh
    exact hn (g.commonNode s.yz.symm s.zw s.xy s.wx.symm h hy hw hh)
  apply Finset.Subset.antisymm hy
  by_contra hh
  apply s.xz
  apply f.nested s.xy.symm s.yz
  rw [g.symm y x, g.symm y z]
  exact ⟨⟨hy,hh⟩,hm⟩

private theorem oppositeCorner (g : PrismGeometry G D) (m : PrismMarks G D)
    (f : PrismFilter G D) (s : PrismSquare G x y z w)
    (h : D.tag x y = D.tag x w) : D.tag z y = D.tag z w := by
  by_contra hn
  have hp := oppEqual g f s h hn
  have hq := oppEqual g f s.rev h.symm (Ne.symm hn)
  rw [g.P_symm z y] at hp
  rw [← PrismLabels.P_eq h] at hq
  have hr : D.tag x y = D.tag w x := h.trans (g.symm x w)
  have hs := PrismLabels.P_eq hr
  have hne : D.tag y z ≠ D.tag z w := by rwa [g.symm y z]
  have hb : D.tag y z = D.tag x y := by
    rcases m.repeatEdge s.rot (le_of_eq (hp.symm.trans hq)) (le_of_eq (hp.symm.trans hs))
        (le_of_eq hp.symm) with hb | hb | hb
    · exact (hne hb).elim
    · exact hb.trans hr.symm
    · exact hb
  have hc : D.tag z w = D.tag x y := by
    rcases m.repeatEdge s.rot.rot (le_of_eq (hq.symm.trans hs)) (le_of_eq hq.symm)
        (le_of_eq (hq.symm.trans hp)) with hc | hc | hc
    · exact hc.trans hr.symm
    · exact hc
    · exact (hne hc.symm).elim
  exact hne (hb.trans hc.symm)

private structure Bad (G : SimpleGraph V) (D : PrismLabels Ω V) (x y z w : V) : Prop where
  sq : PrismSquare G x y z w
  fail : ¬D.corners x y z w

private theorem Bad.rot (b : Bad G D x y z w) : Bad G D y z w x :=
  ⟨b.sq.rot, fun h => b.fail (PrismLabels.corners_unrot h)⟩

private theorem Bad.rev (b : Bad G D x y z w) : Bad G D x w z y :=
  ⟨b.sq.rev, fun h => b.fail (PrismLabels.corners_rev h)⟩

variable (g : PrismGeometry G D) (m : PrismMarks G D) (f : PrismFilter G D)
include g m f

private theorem noTie (b : Bad G D x y z w) : D.tag x y ≠ D.tag x w :=
  fun h => b.fail (Or.inl ⟨h,oppositeCorner g m f b.sq h⟩)

private theorem diag (b : Bad G D x y z w) : D.P y w ⊆ D.P x y := by
  by_contra h
  exact noTie g m f b (g.commonRow b.sq.xy b.sq.wx.symm h)

private theorem repeatOpp (b : Bad G D x y z w) (h₁ : D.P x y ⊆ D.P y z)
    (h₂ : D.P x y ⊆ D.P z w) (h₃ : D.P x y ⊆ D.P w x) :
    D.tag x y = D.tag z w := by
  rcases m.repeatEdge b.sq h₁ h₂ h₃ with h|h|h
  · rw [g.symm x y] at h
    exact (noTie g m f b.rot h.symm).elim
  · exact h
  · rw [g.symm w x] at h
    exact (noTie g m f b h).elim

private theorem adjacentCommon (b : Bad G D x y z w) {i : Finset Ω}
    (h₁ : i ∈ D.P x y) (h₂ : i ∈ D.P y z) :
    i ∈ D.P z w ∧ i ∈ D.P w x := by
  have h₀ : i ∈ D.P x z := g.trans (by rwa [g.P_symm y x]) h₂
  have h₃ := diag g m f b.rot.rot.rot h₀
  exact ⟨g.trans h₀ (by rwa [g.P_symm x w]), h₃⟩

private theorem noNext (b : Bad G D x y z w) : ¬D.P x y ⊆ D.P y z := by
  intro h₁
  have h₂ : D.P x y ⊆ D.P z w := fun _ hi => (adjacentCommon g m f b hi (h₁ hi)).1
  have h₃ : D.P x y ⊆ D.P w x := fun _ hi => (adjacentCommon g m f b hi (h₁ hi)).2
  have ha := repeatOpp g m f b h₁ h₂ h₃
  have hn : D.tag x y ≠ D.tag y z := by
    rw [g.symm x y]
    exact (noTie g m f b.rot).symm
  have hq : D.P x y ≠ D.P y z := by
    intro h
    have h' : D.P y z ⊆ D.P x y := le_of_eq h.symm
    have ht := repeatOpp g m f b.rot (Finset.Subset.trans h' h₂)
      (Finset.Subset.trans h' h₃) h'
    exact hn (m.noAlt b.sq h ha ht)
  have hs : D.P x y ≠ D.P w x := by
    intro h
    have h' : D.P w x ⊆ D.P x y := le_of_eq h.symm
    have ht := repeatOpp g m f b.rot.rot.rot h' (Finset.Subset.trans h' h₁)
      (Finset.Subset.trans h' h₂)
    exact hq (h.trans (PrismLabels.P_eq ht))
  have hp := Finset.ssubset_iff_subset_ne.mpr ⟨h₁,hq⟩
  have hp' := Finset.ssubset_iff_subset_ne.mpr ⟨h₃,hs⟩
  have hm := f.parallel b.sq ha hp hp'
  apply b.sq.xz
  apply f.nested b.sq.xy.symm b.sq.yz
  rw [g.symm y x]
  exact ⟨hp,hm⟩

private theorem outside (b : Bad G D x y z w) :
    ∃ i ∈ D.P y z, i ∉ D.P x y ∧ i ∉ D.P z w := by
  obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp (noNext g m f b.rot)
  exact ⟨i,hi,fun hj => hni (adjacentCommon g m f b hj hi).1,hni⟩

private theorem opposing (b : Bad G D x y z w) : D.P x y = D.P z w := by
  apply g.opposite b.sq (outside g m f b)
  obtain ⟨i,hi,h₁,h₂⟩ := outside g m f b.rot.rot
  exact ⟨i,hi,h₂,h₁⟩

/-- Assuming no repeated diagonal, adjacent row sets are incomparable.
The two opposite-edge identifications then give a forbidden alternation. -/
public theorem corners (s : PrismSquare G x y z w) : D.corners x y z w := by
  by_contra hn
  have b : Bad G D x y z w := ⟨s,hn⟩
  obtain ⟨_,hi,hni,_⟩ := outside g m f b
  exact f.noAlt s (opposing g m f b) (opposing g m f b.rot)
    (noNext g m f b) (fun hh => hni (hh hi))

end SquareProof

/-- The four geometric and filtering conclusions needed below the construction. -/
public theorem cornerRules (geom : PrismGeometry G D) (marks : PrismMarks G D)
    (filt : PrismFilter G D) : CornerRules G D where
  symm := geom.symm
  triangle := geom.triangle marks
  nested := filt.nested
  square := SquareProof.corners geom marks filt

end Six
