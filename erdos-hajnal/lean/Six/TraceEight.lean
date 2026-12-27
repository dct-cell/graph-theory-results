module

public import Six.TraceBases
public import Six.TraceChoice
public import Six.CornerMoves

/-! Shattering nine vertices contradicts the two corner labellings. -/

@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset
variable {Ω Ω' V : Type} {G : SimpleGraph V} {X S : Finset V}
    {D : PrismLabels Ω V} {D' : PrismLabels Ω' V}

theorem thin_of_no_base (r : CornerRules G D) (sub : S ⊆ X)
    (h : ∀ b ∈ S, ¬ BasePoint G D X b) : Thin G X S := by
  intro x hx u hu v hv xu xv uv
  rcases r.triangle xu xv uv with ap | ap | ap
  · exact h u hu ⟨x,hx,v,sub hv,xu,xv,uv,ap⟩
  · exact h v hv ⟨u,sub hu,x,hx,uv,xu.symm,xv.symm,ap⟩
  · exact h u hu ⟨v,sub hv,x,hx,uv.symm,xv.symm,xu.symm,r.apex_swap ap⟩

variable [Fintype V] [DecidableEq V]

theorem no_shattered_nine (r : CornerRules G D) (s : CornerRules Gᶜ D')
    (h : (neighbourhoods G).Shatters X) (hx : X.card = 9) : False := by
  classical
  have me : Meet G X := fun _ ha _ hb => no_disjoint_triples r s h ha hb
  have cap : Capped G X := fun _ ha => no_clique_four r h ha
  have cap' : Capped Gᶜ X := fun _ ha hc =>
    no_independent_four s h ha (G.isClique_compl.mp hc)
  let R := X.filter (BasePoint G D X)
  let B := X \ R
  have hr : R ⊆ X := filter_subset _ _
  have hb : B ⊆ X := sdiff_subset
  have hd : Disjoint B R := sdiff_disjoint
  have part : ∀ x ∈ X, x ∈ B ∨ x ∈ R := by
    intro x hx
    by_cases xr : x ∈ R
    · exact Or.inr xr
    · exact Or.inl (mem_sdiff.mpr ⟨hx,xr⟩)
  have he : B.card + R.card = 9 := (card_sdiff_add_card_eq_card hr).trans hx
  have blue : Thin G X B := thin_of_no_base r hb (by
    intro b hb p
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,p⟩))
  have red : Thin Gᶜ X R := thin_of_no_base s hr (by
    intro b hb p
    exact no_double_base r s h (hr hb) (mem_filter.mp hb).2 p)
  by_cases big : 5 ≤ B.card
  · exact no_nine_partition me cap cap' hx hb hr hd part he big blue red
  · refine no_nine_partition me.flip cap' ?_ hx hr hb hd.symm
      (fun x hx => (part x hx).symm) (by omega) (by omega) red ?_
    · simpa only [compl_compl] using cap
    · simpa only [compl_compl] using blue

theorem vcDim_le_eight (r : CornerRules G D) (s : CornerRules Gᶜ D') :
    (neighbourhoods G).vcDim ≤ 8 := by
  unfold Finset.vcDim
  apply Finset.sup_le
  intro Y hY
  by_contra! hn
  obtain ⟨X,sub,eq⟩ := exists_subset_card_eq (show 9 ≤ Y.card by omega)
  exact no_shattered_nine r s ((mem_shatterer.mp hY).mono_right sub) eq

end Six.Intervals
