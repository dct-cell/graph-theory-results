module

public import Six.GeometryTraceRamsey

/-! A partition coming from the two labellings of a shattered set. -/

@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {X S A B R : Finset V}

def Thin (G : SimpleGraph V) (X S : Finset V) : Prop :=
  ∀ x ∈ X, ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → ¬G.Adj u v

def Meet (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ C ⊆ X, ∀ I ⊆ X, Disjoint C I → G.IsClique C → G.IsIndepSet I →
    3 ≤ C.card → 3 ≤ I.card → False

def Capped (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ C ⊆ X, G.IsClique C → C.card ≤ 3

theorem Meet.flip (h : Meet G X) : Meet Gᶜ X :=
  fun C hc I hi hd a b nc ni => h I hi C hc hd.symm
    (G.isIndepSet_compl.mp b) (G.isClique_compl.mp a) ni nc

theorem Thin.small (h : Thin G X S) (ha : A ⊆ X) (cl : G.IsClique A)
    (n : 3 ≤ A.card) [DecidableEq V] : (A ∩ S).card ≤ 1 := by
  by_contra! hn
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hn
  have hp : (A \ {u,v}).Nonempty := by
    apply card_pos.mp
    have h1 := card_sdiff_add_card_inter A ({u,v} : Finset V)
    have h2 := card_le_card (show A ∩ ({u,v} : Finset V) ⊆ {u,v} from inter_subset_right)
    rw [card_pair huv] at h2
    omega
  obtain ⟨x,hx⟩ := hp
  obtain ⟨xa,hne⟩ := mem_sdiff.mp hx
  obtain ⟨ua,us⟩ := mem_inter.mp hu
  obtain ⟨va,vs⟩ := mem_inter.mp hv
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact h x (ha xa) u us v vs (cl xa ua hne.1) (cl xa va hne.2) (cl ua va huv)

theorem Thin.stable (h : Thin G X S) (hs : S ⊆ X) (sub : A ⊆ S)
    (hc : 6 ≤ A.card) :
    ∃ I ⊆ A, 3 ≤ I.card ∧ G.IsIndepSet I := by
  classical
  have h22 : RamseyBound G 2 2 2 := step G (by decide) (leftOne G 2) (rightOne G 2)
  have h23 : RamseyBound G 2 3 3 := step G (by decide) (leftOne G 3) h22
  have h32 : RamseyBound G 3 2 3 := step G (by decide) h22 (rightOne G 3)
  have h33 : RamseyBound G 3 3 6 := step G (by decide) h23 h32
  apply (h33 A hc).resolve_left
  rintro ⟨C,hC,hn,hcl⟩
  have hcs := hC.trans sub
  have hu := h.small (hcs.trans hs) hcl hn
  rw [inter_eq_left.mpr hcs] at hu
  omega

theorem Thin.red_pair (h : Thin G X S) (me : Meet G X)
    (cap : Capped G X) (hs : S ⊆ X) (hr : R ⊆ X)
    (dis : Disjoint S R) (num : S.card + R.card = 9)
    (ht : ∃ C ⊆ X, 3 ≤ C.card ∧ G.IsClique C) :
    ∃ u ∈ R, ∃ v ∈ R, Gᶜ.Adj u v := by
  classical
  by_contra! hno
  have cl : G.IsClique R := by
    intro u hu v hv hne
    by_contra hn
    exact hno u hu v hv ⟨hne,hn⟩
  have ub := cap R hr cl
  obtain ⟨I,hI,ni,hi⟩ := h.stable hs (Subset.refl S) (by omega)
  have lo : R.card ≤ 2 := by
    by_contra! hn
    exact me R hr I (hI.trans hs) (dis.symm.mono_right hI) cl hi hn ni
  obtain ⟨C,hC,nc,cs⟩ := ht
  have hsmall := h.small hC cs nc
  rw [inter_comm] at hsmall
  have hcard := card_sdiff_add_card_inter S C
  obtain ⟨J,hJ,nj,js⟩ := h.stable hs (A := S \ C) sdiff_subset (by omega)
  exact me C hC J (hJ.trans (sdiff_subset.trans hs))
    (disjoint_sdiff.mono_right hJ) cs js nc nj

theorem Thin.cover (blue : Thin G X S) (red : Thin Gᶜ X R)
    (hs : S ⊆ X) (hr : R ⊆ X) (dis : Disjoint S R)
    (big : 5 ≤ S.card) (cap : Capped Gᶜ X)
    (p : ∃ u ∈ R, ∃ v ∈ R, Gᶜ.Adj u v) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card + B.card = S.card ∧
      A.card = 3 ∧ 2 ≤ B.card ∧ G.IsIndepSet A ∧ G.IsIndepSet B := by
  classical
  obtain ⟨u,hu,v,hv,nuv⟩ := p
  let Y := S.filter (G.Adj u)
  let Z := S \ Y
  have ys : Y ⊆ S := filter_subset _ _
  have zs : Z ⊆ S := sdiff_subset
  have iy : G.IsIndepSet Y := by
    intro a ha b hb _
    exact blue u (hr hu) a (ys ha) b (ys hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have nv (a : V) (ha : a ∈ Z) : G.Adj v a := by
    have ne (t : V) (ht : t ∈ R) : a ≠ t :=
      fun e => Finset.disjoint_left.mp dis (zs ha) (e.symm ▸ ht)
    have hnu : ¬ G.Adj u a := fun h' => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨zs ha,h'⟩)
    by_contra hn
    exact red a (hs (zs ha)) u hu v hv ⟨ne u hu,fun z => hnu z.symm⟩
      ⟨ne v hv,fun z => hn z.symm⟩ nuv
  have iz : G.IsIndepSet Z := by
    intro a ha b hb _
    exact blue v (hr hv) a (zs ha) b (zs hb) (nv a ha) (nv b hb)
  have cy := cap Y (ys.trans hs) (G.isClique_compl.mpr iy)
  have cz := cap Z (zs.trans hs) (G.isClique_compl.mpr iz)
  have ce : Z.card + Y.card = S.card := card_sdiff_add_card_eq_card ys
  by_cases he : Y.card = 3
  · exact ⟨Y,Z,ys,zs,disjoint_sdiff,by omega,he,by omega,iy,iz⟩
  · exact ⟨Z,Y,zs,ys,sdiff_disjoint,ce,by omega,by omega,iz,iy⟩

end Six.Intervals
