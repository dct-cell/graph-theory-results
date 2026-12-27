module

public import Six.TraceSides
public import Six.TraceNine
public import Six.TraceFour

/-! The final nine-vertex argument for a family of open neighbourhoods. -/
@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {X A S R : Finset V}

theorem Meet.hit (me : Meet G X)
    (ha : A ⊆ X) (na : 3 ≤ A.card) (ia : G.IsIndepSet A)
    {u v w : V} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) :
    u ∈ A ∨ v ∈ A ∨ w ∈ A := by
  classical
  by_contra! hn
  have hs : ({u,v,w} : Finset V) ⊆ X :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have dis : Disjoint ({u,v,w} : Finset V) A := by
    simp [hn.1,hn.2.1,hn.2.2]
  have cl : G.IsClique (({u,v,w} : Finset V) : Set V) := by
    rw [coe_insert,coe_insert,coe_singleton,isClique_insert,isClique_pair]
    refine ⟨fun _ => vw,?_⟩
    intro z hz _
    rcases hz with rfl|hz
    · exact uv
    · change z = w at hz
      exact hz.symm ▸ uw
  exact me _ hs _ ha dis cl ia (by simp [uv.ne,uw.ne,vw.ne]) na

theorem no_nine_partition
    (me : Meet G X) (cap : Capped G X) (cap' : Capped Gᶜ X)
    (hx : X.card = 9) (hs : S ⊆ X) (hr : R ⊆ X)
    (dis : Disjoint S R) (part : ∀ x ∈ X, x ∈ S ∨ x ∈ R)
    (num : S.card + R.card = 9) (big : 5 ≤ S.card)
    (blue : Thin G X S) (red : Thin Gᶜ X R) : False := by
  classical
  have tri : ∃ C ⊆ X, 3 ≤ C.card ∧ G.IsClique C := by
    apply (ramsey_nine G X hx).resolve_right
    rintro ⟨C,hC,nC,h⟩
    have hsmall := cap' C hC (G.isClique_compl.mpr h)
    omega
  have p := blue.red_pair me cap hs hr dis num tri
  obtain ⟨A,B,hA,hB,dab,nab,na,nb,ia,ib⟩ := blue.cover red hs hr dis big cap' p
  obtain ⟨C,hC,nc,cl⟩ := tri
  have hca : ¬ Disjoint C A := fun d => me C hC A (hA.trans hs) d cl ia nc na.ge
  obtain ⟨a,ac,aa⟩ := Finset.not_disjoint_iff.mp hca
  have small := blue.small hC cl nc
  have others (x : V) (xc : x ∈ C) (ne : x ≠ a) : x ∈ R := by
    apply (part x (hC xc)).resolve_left
    intro xs
    exact ne (card_le_one_iff.mp small (mem_inter.mpr ⟨xc,xs⟩) (mem_inter.mpr ⟨ac,hA aa⟩))
  have drb := dis.symm.mono_right hB
  have dcb : Disjoint C B := by
    refine disjoint_left.mpr fun x xc xb => ?_
    have ne : x ≠ a := fun e => disjoint_left.mp dab aa (e ▸ xb)
    exact disjoint_left.mp drb (others x xc ne) xb
  have eb : B.card = 2 := by
    by_contra hn
    exact me C hC B (hB.trans hs) dcb cl ib nc (by omega)
  have er : R.card = 4 := by omega
  have hax := hA.trans hs
  have hbx := hB.trans hs
  apply no_four_trace hr hax hbx er.ge drb red
  · intro x xm y ym z zm xy xz yz
    have sub : R ∪ B ⊆ X := union_subset hr hbx
    have da : Disjoint A (R ∪ B) := disjoint_union_right.mpr ⟨dis.mono_left hA,dab⟩
    rcases me.hit hax na.ge ia (sub xm) (sub ym) (sub zm) xy xz yz with h|h|h
    · exact disjoint_left.mp da h xm
    · exact disjoint_left.mp da h ym
    · exact disjoint_left.mp da h zm
  · obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp
      (show 1 < (C.erase a).card by rw [card_erase_of_mem ac]; omega)
    obtain ⟨nu,uc⟩ := mem_erase.mp hu
    obtain ⟨nv,vc⟩ := mem_erase.mp hv
    exact ⟨a,aa,u,others u uc nu,v,others v vc nv,cl ac uc nu.symm,
      cl ac vc nv.symm,cl uc vc hne⟩
  · intro x xa u ur v vr xu xv uv t tr ntu ntv
    by_contra! hn
    have ht : t ∉ B := disjoint_left.mp drb tr
    have stable : G.IsIndepSet ((insert t B : Finset V) : Set V) := by
      rw [← isClique_compl,coe_insert,isClique_insert]
      exact ⟨G.isClique_compl.mpr ib,fun b hb ne => ⟨ne,hn b hb⟩⟩
    have n : 3 ≤ (insert t B).card := by rw [card_insert_of_notMem ht,eb]
    have rt (z : V) (zr : z ∈ R) : z ∉ B := disjoint_left.mp drb zr
    have na' : t ≠ x := fun e => disjoint_left.mp dis (hA xa) (e ▸ tr)
    have nx : x ∉ B := disjoint_left.mp dab xa
    have bad := me.hit (insert_subset (hr tr) hbx) n stable (hax xa) (hr ur) (hr vr) xu xv uv
    simp [na'.symm,ntu.symm,ntv.symm,nx,rt u ur,rt v vr] at bad

end Six.Intervals
