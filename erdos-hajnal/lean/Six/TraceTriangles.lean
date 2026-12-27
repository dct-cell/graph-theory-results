module

public import Six.GeometryVC
public import Six.PrismCycle

/-! A shattered set cannot contain disjoint triples that are a clique
and an independent set, respectively. -/

@[expose] public section

namespace Six.Intervals

open SimpleGraph Finset

variable {Ω Ω' W : Type} {F : SimpleGraph W}
  {D₁ : PrismLabels Ω W} {D₂ : PrismLabels Ω' W}
  {A B X : Finset W}

/-- Choose the order on a triangle so its first vertex is the apex. -/
theorem ordered_triple (r : CornerRules F D₁) (h : F.IsClique A)
    (hc : 3 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, F.Adj a b ∧ F.Adj a c ∧ F.Adj b c ∧ D₁.apex a b c := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have h₂ : 1 < (A.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb,c,hc',hbc⟩ := one_lt_card.mp h₂
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  obtain ⟨hca,hc''⟩ := mem_erase.mp hc'
  have ab := h ha hb' hba.symm
  have ac := h ha hc'' hca.symm
  have bc := h hb' hc'' hbc
  rcases r.triangle ab ac bc with e | e | e
  · exact ⟨a,ha,b,hb',c,hc'',ab,ac,bc,e⟩
  · exact ⟨b,hb',c,hc'',a,ha,bc,ab.symm,ac.symm,e⟩
  · exact ⟨c,hc'',a,ha,b,hb',ac.symm,bc.symm,ab,e⟩

/-- The two singleton traces at the ends of a triangle base force nonadjacency. -/
theorem separated (r : CornerRules F D₁) {a b c x y : W}
    (ap : D₁.apex a b c) (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (ax : ¬F.Adj a x) (ay : ¬F.Adj a y)
    (bx : F.Adj b x) (cy : F.Adj c y)
    (by' : ¬F.Adj b y) (cx : ¬F.Adj c x) : ¬ F.Adj x y := by
  intro xy
  exact r.noBaseSquare ap ab ac
    ⟨bc,cy,xy.symm,bx.symm,by',cx,fun e => ay (e ▸ ab),fun e => ax (e ▸ ac)⟩ ax ay

variable [Fintype W] [DecidableEq W]

/-- The positive traces are {b,d,f} and {c,d,e}. Their restrictions to the
two triples force opposite conclusions for the two witnesses. -/
theorem no_disjoint_triples (r₁ : CornerRules F D₁) (r₂ : CornerRules Fᶜ D₂)
    (hs : (neighbourhoods F).Shatters X)
    (hA : A ⊆ X) (hB : B ⊆ X) (hd : Disjoint A B)
    (ha : F.IsClique A) (hb : F.IsIndepSet B)
    (hca : 3 ≤ A.card) (hcb : 3 ≤ B.card) : False := by
  obtain ⟨a,haA,b,hbA,c,hcA,ab,ac,bc,ap⟩ := ordered_triple r₁ ha hca
  obtain ⟨d,hdB,e,heB,f,hfB,de,df,ef,dp⟩ :=
    ordered_triple r₂ ((F.isClique_compl).mpr hb) hcb
  have dis {u v : W} (hu : u ∈ A) (hv : v ∈ B) : u ≠ v :=
    fun h => Finset.disjoint_left.mp hd hu (h.symm ▸ hv)
  have sx : ({b,d,f} : Finset W) ⊆ X :=
    insert_subset (hA hbA) (insert_subset (hB hdB) (singleton_subset_iff.mpr (hB hfB)))
  have sy : ({c,d,e} : Finset W) ⊆ X :=
    insert_subset (hA hcA) (insert_subset (hB hdB) (singleton_subset_iff.mpr (hB heB)))
  obtain ⟨x,hx⟩ := get_trace hs sx
  obtain ⟨y,hy⟩ := get_trace hs sy
  have bx := (hx b (hA hbA)).mpr (by simp)
  have cy := (hy c (hA hcA)).mpr (by simp)
  have dx := (hx d (hB hdB)).mpr (by simp)
  have dy := (hy d (hB hdB)).mpr (by simp)
  have ey := (hy e (hB heB)).mpr (by simp)
  have fx := (hx f (hB hfB)).mpr (by simp)
  have ax : ¬F.Adj a x := by
    rw [hx a (hA haA)]
    simp [ab.ne, dis haA hdB, dis haA hfB]
  have ay : ¬F.Adj a y := by
    rw [hy a (hA haA)]
    simp [ac.ne, dis haA hdB, dis haA heB]
  have by' : ¬F.Adj b y := by
    rw [hy b (hA hbA)]
    simp [bc.ne, dis hbA hdB, dis hbA heB]
  have cx : ¬F.Adj c x := by
    rw [hx c (hA hcA)]
    simp [bc.ne.symm, dis hcA hdB, dis hcA hfB]
  have ex : Fᶜ.Adj e x := by
    refine ⟨fun h => de.2 (h.symm ▸ dx),?_⟩
    rw [hx e (hB heB)]
    simp [(dis hbA heB).symm, de.ne.symm, ef.ne]
  have fy : Fᶜ.Adj f y := by
    refine ⟨fun h => df.2 (h.symm ▸ dy),?_⟩
    rw [hy f (hB hfB)]
    simp [(dis hcA hfB).symm, df.ne.symm, ef.ne.symm]
  have hn := separated r₁ ap ab ac bc ax ay bx cy by' cx
  have hn' := separated r₂ dp de df ef (x := x) (y := y)
    (fun h => h.2 dx) (fun h => h.2 dy) ex fy (fun h => h.2 ey) (fun h => h.2 fx)
  exact hn' ⟨fun h => by' (h ▸ bx), hn⟩

theorem no_clique_four (r : CornerRules F D₁)
    (hs : (neighbourhoods F).Shatters X) (hA : A ⊆ X) (ha : F.IsClique A) :
    A.card ≤ 3 := by
  by_contra! hc
  obtain ⟨p,hp,q,hq,u,hu,v,hv,_,_,hpu,hpv,hqu,hqv,hno⟩ := missing_pair r ha hc
  have ht : ({p,q} : Finset W) ⊆ X := insert_subset (hA hp) (singleton_subset_iff.mpr (hA hq))
  obtain ⟨y,hy⟩ := get_trace hs ht
  exact hno y ((hy p (hA hp)).mpr (by simp)) ((hy q (hA hq)).mpr (by simp))
    (fun h => (by simpa [hpu.symm,hqu.symm] using (hy u (hA hu)).mp h))
    (fun h => (by simpa [hpv.symm,hqv.symm] using (hy v (hA hv)).mp h))

theorem no_independent_four (r : CornerRules Fᶜ D₂)
    (hs : (neighbourhoods F).Shatters X) (hB : B ⊆ X) (hb : F.IsIndepSet B) :
    B.card ≤ 3 := by
  by_contra! hc
  have hcl : Fᶜ.IsClique B := (F.isClique_compl).mpr hb
  obtain ⟨p,hp,q,hq,u,hu,v,hv,_,_,hpu,hpv,hqu,hqv,hno⟩ := missing_pair r hcl hc
  have ht : ({u,v} : Finset W) ⊆ X := insert_subset (hB hu) (singleton_subset_iff.mpr (hB hv))
  obtain ⟨y,hy⟩ := get_trace hs ht
  have huy := (hy u (hB hu)).mpr (by simp)
  have hvy := (hy v (hB hv)).mpr (by simp)
  have hpy : p ≠ y := fun he => hb hu hp hpu.symm (he.symm ▸ huy)
  have hqy : q ≠ y := fun he => hb hu hq hqu.symm (he.symm ▸ huy)
  refine hno y ⟨hpy,?_⟩ ⟨hqy,?_⟩ (fun h => h.2 huy) (fun h => h.2 hvy)
  · rw [hy p (hB hp)]
    simp [hpu,hpv]
  · rw [hy q (hB hq)]
    simp [hqu,hqv]

end Six.Intervals
